import Lean.Replay
import Lean.Util.Path
open Lean
/-- Read project constants from the compiled files. Import only their external
dependencies into a fresh environment, then ask the kernel to replay them. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a module list")
  let names := ((← IO.FS.readFile file).splitOn "\n").map String.trim |>.filter (· != "")
  let mut deps : Array Import := #[]
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut skipped := 0
  for n in names do
    let (md, _) ← readModuleData (← findOLean n.toName)
    for i in md.imports do
      unless names.contains i.module.toString || deps.any (·.module == i.module) do
        deps := deps.push { module := i.module }
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        IO.println s!"Compiler-only unsafe/partial entry {ci.name} in {n}"
      match ci with
      | .axiomInfo _ => throw (IO.userError s!"unexpected axiom {ci.name}")
      | .thmInfo _ =>
        if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsafe theorem {ci.name}")
        thms := thms + 1
      | _ => pure ()
      if let some earlier := project[ci.name]? then
        unless earlier.type == ci.type && earlier.value? == ci.value? do
          throw (IO.userError s!"conflicting project declarations {ci.name}")
      project := project.insert ci.name ci
  IO.println s!"REPLAY modules={names.length} constants={project.size} theoremEntries={thms} unsafeOrPartial={skipped}"
  let env ← importModules deps {}
  let mut shadowed := 0
  -- Two separate imports may generate the very same equation lemma.
  -- Check the type against the imported one, then recheck our proof
  -- under a fresh name, leaving the base environment unchanged.
  let mut replayMap := project
  for (n,ci) in project.toList do
    if let some prior := env.find? n then
      if n.toString.startsWith "Lp." then throw (IO.userError s!"duplicate project declaration {ci.name}")
      unless prior.type == ci.type do throw (IO.userError s!"conflicting imported type {n}")
      match ci, prior with
      | .thmInfo val, .thmInfo _ =>
          let alt := `ReplayShared ++ n
          if env.contains alt || project.contains alt then throw (IO.userError s!"alias conflict {alt}")
          replayMap := (replayMap.erase n).insert alt (.thmInfo {val with name := alt})
          IO.println s!"Rechecking shared equation theorem {n} as {alt}"
      | _, _ => throw (IO.userError s!"unexpected shared definition {n}")
      shadowed := shadowed + 1
  IO.println s!"Base imports={deps.size} shared={shadowed}"
  let env' ← env.replay replayMap
  for (n,ci) in replayMap.toList do
    unless ci.isUnsafe || ci.isPartial || env'.contains n do
      throw (IO.userError s!"missing declaration {n}")
  IO.println "KERNEL REPLAY COMPLETE"

