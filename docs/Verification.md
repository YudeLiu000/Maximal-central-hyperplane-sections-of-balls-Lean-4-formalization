# Building and verifying the formalization

Run all commands from the directory that contains [`lakefile.lean`](../lakefile.lean). The same commands work in a POSIX shell or PowerShell. A fresh checkout needs network access for the toolchain, Git dependencies and Mathlib cache.

## 1. Reproduce the environment

Install [Git](https://git-scm.com/downloads) and [elan](https://github.com/leanprover/elan). Elan reads [`lean-toolchain`](../lean-toolchain) when you invoke Lean or Lake in this directory. Check the selected toolchain before building.

```sh
lean --version
lake --version
```

The expected Lean version is **4.24.0**. The [Lake manifest](../lake-manifest.json) pins [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and its eight transitive packages. Keep the manifest in place. Running `lake update` can change the selected dependencies.

## 2. Build the proofs

```sh
lake exe cache get
lake build
```

The first command downloads precompiled Mathlib artifacts. Lake builds the project's own Lean modules from source. A first build can take a substantial amount of time. Later builds reuse unchanged local artifacts.

The default library, `LpSections`, reads its 398 module names from [`Proofs/modules.txt`](../Proofs/modules.txt). These are flat Lean module names, so the entry point is `import Original`. The library enables `warningAsError`. The source files contain `#check` and `#print` commands that produce informational output.

For a clean reproduction, start in a new checkout at the same commit and run the two commands above. This keeps the previous build available for comparison.

## 3. Audit the declarations and proof dependencies

```sh
lake env lean -j 2 -DwarningAsError=true checks/Audit.lean
```

[`Audit.lean`](../checks/Audit.lean) imports `Original`. It checks that all listed proof modules are present, collects axioms across the project declarations, checks selected types and tests specified dependencies in compiled declaration bodies. An unexpected axiom, a missing required reference or a forbidden dependency causes the command to fail.

The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. This excludes `sorryAx`. The order of the axiom names in the output may vary.

The audit prints a long list of declarations. Look for the following summary lines and a successful exit code.

```text
AUDIT modules=398 declarations=9123 theorems=7668 axioms=[propext, Quot.sound, Classical.choice]
PROOF EDGES 1771
CHECKED ROUTES required=4329 excluded=486
AUDIT COMPLETE
```

The dependency checks concern references in proof terms. A reference to a theorem with several conclusions does not by itself establish that every component is used. Inspect the relevant proof when the exact use of a component matters.

## 4. Replay the compiled project

```sh
lake env lean -j 2 -DwarningAsError=true --run checks/ReplayProject.lean Proofs/modules.txt
```

[`ReplayProject.lean`](../checks/ReplayProject.lean) loads the project declarations from the compiled modules. It creates a fresh environment with their external imports and asks the Lean kernel to replay the project declarations. It rejects project axioms, unsafe or partial theorem entries, and conflicting definitions. Shared equation theorems that are already in the imported libraries are checked under fresh names after the types have been compared.

Expected summary lines include

```text
REPLAY modules=398 constants=9082 theoremEntries=7668 unsafeOrPartial=15
KERNEL REPLAY COMPLETE
```

The audit counts declaration entries across modules. Replay counts distinct names after checking duplicate entries for consistency. The 15 skipped entries are compiler-generated recursive implementations with names ending in `._unsafe_rec`. None is a theorem. The imported Lean and Mathlib environment remains part of the trusted base for this replay.

## 5. Read the result

For the exact theorem statements, see [`Original.lean`](../Proofs/Original.lean#L82-L141). For a shorter interactive check, use the following in a Lean editor after building.

```lean
import Original

#check Lp.original_main
#print axioms Lp.original_main
#print axioms Lp.original_with_bounds
#print axioms Lp.original_complete
```

The checks above establish the Lean statements relative to the listed axioms. Comparing their mathematical meaning with the paper requires reading the [definitions and theorem statements](Results.md).

## Continuous integration

The [GitHub Actions workflow](../.github/workflows/verify.yml) runs on pushes, pull requests and manual dispatch. It uses [Lean Action](https://github.com/leanprover/lean-action) to install the toolchain. It then fetches the Mathlib cache for the imported modules, builds the proofs, runs the audit and checks the replay completion message. No local build artifacts are committed.

## Troubleshooting

- **Unexpected Lean version.** Check the working directory and any local toolchain override with `elan show`.
- **Missing dependency or failed download.** Check access to GitHub and the Mathlib cache, then retry `lake exe cache get`. Keep the pinned versions when diagnosing a failure.
- **Unknown module `Original` or missing `.olean` file.** Complete `lake build` first. Run the checks through `lake env` so Lean uses the project search path.
- **Memory pressure.** Set `LEAN_NUM_THREADS=2` before starting Lake on a smaller machine. In PowerShell use `$env:LEAN_NUM_THREADS = "2"`. The `-j 2` options in the verification commands apply to those Lean invocations.
