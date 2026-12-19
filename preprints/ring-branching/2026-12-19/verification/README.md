# What was verified

The release contains 633 Lean source modules. The local bounded runs used the pinned Lean 4.28.0 toolchain, cached dependencies, a 4 GiB process-tree cap and no swap for the build scopes. The helper first inspected the dependency selections and then completed the focused builds. Compilation from an empty dependency cache has not been tested.

| Selection | Entry points | Project modules |
| --- | ---: | ---: |
| [Ring geometry](ring.targets) · [modules](ring.modules) | 33 | 371 |
| [Spin and positive filters](spin.targets) · [modules](spin.modules) | 4 | 358 |

The [Lean source hashes](lean.sha256) cover the union. The [assertion inventory](assertions.txt) counts the 287 additions to [the Stereolib baseline](https://github.com/graviterra/stereolib/tree/d2f8de92046511c4c69387fb6bcf39e9c628894b), including 218 ring modules with 1,111 kernel-only assertions. The additions also contain spin results and required supporting lemmas. The archive preserves the exact development sources used for the checks. Eight pre-existing Stereolib prerequisites have different comments or formatting in that checkout.

The [kernel-only check](../TetraStereo/KernelOnly.lean) inspects the axioms of a named declaration and its dependencies. It permits propositional extensionality, classical choice and quotient soundness. A proof check certifies the statement with its hypotheses.

A separate run of the pinned toolchain’s `leanchecker` replayed all 633 [project modules](kernel-replay.txt) from their compiled imports. Four one-thread processes shared a single 15 GiB cgroup with swap disabled. The replay list matched the complete union of both plans. This used the Lean kernel and existing imported dependencies. It was not a second implementation of Lean or a fresh build of Mathlib.

The [spin calculation](mirror.txt) was rerun with SymPy 1.14.0. The [contact calculation](../assets/ring-chemistry/contacts.json) was reproduced with RDKit 2025.09.6. These supplementary checks establish neither physical populations nor experimental resolution.

[Build and replay instructions](../docs/BUILDING.md) · [Research guide](../README.md)
