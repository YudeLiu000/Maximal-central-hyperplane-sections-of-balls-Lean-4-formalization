import Lake
open Lake DSL

package lpMaximalSections

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.24.0"

-- These modules have flat names. The replay checker uses the same list.
@[default_target]
lean_lib LpSections where
  srcDir := "Proofs"
  roots := ((include_str "Proofs/modules.txt").splitOn "\n" |>.map String.trim
    |>.filter (· != "") |>.map String.toName).toArray
  leanOptions := #[⟨`warningAsError, true⟩]
