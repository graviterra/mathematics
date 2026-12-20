# Verification report

**The maximum volume of maximal hollow lattice polytopes**

Michael Reale · Graviterra, California, USA · mreale@graviterra.org ·
Lean 4.28.0 · 20 December 2026 UTC

## What was checked

The [printed statements and axiom lists](theorem.txt) come directly from elaboration of the three theorem files. The original main theorem needs no hypothesis except a natural number indexing the positive dimension. It proves membership, volume, the bound for all competitors and the lattice automorphism in the equality case. The readable form uses ordinary volume. The projection corollary covers d ≥ 2.

| Check | Record |
| --- | --- |
| Pinned toolchain and dependencies | Lean 4.28.0 release commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b` and [nine pinned Git sources](deps.txt) |
| Cold start | [Preflight](preexisting-artifacts.txt) identified only the ProofWidgets package lock trace. The [JavaScript frontend](widgets.log) was built first. The [empty scan](pre-lean.txt) records the absence of compiled Lean libraries before the proof build. |
| Incoming proof | [Build and ordinary replay](cold.log) cover 137 original modules and the required [2,698 dependency modules](dependency-counts.txt), including 2,432 Mathlib modules. Every one of the [137 compiled local hashes](compare-original.log) matches the incoming archived manifest. |
| Main theorem | [113-module plan](HollowAverkov.plan) and [official fresh replay](HollowAverkov.log) of `TetraStereo.HollowAverkov` including its imports, from an empty kernel environment. |
| Three new files | [Additional build](new2.log) reused only the newly compiled closure from the same cold run. [Separate ordinary replay](extras-replay.log) covers each new module. |
| Source and replay coverage | [Post-build comparison](coverage.log) checks every planned local module against the build and both ordinary replays. [Compiled fingerprints](compiled.sha256) cover all 140 local modules. |
| Combined fresh replay | [Audit log](combined.log) records the 4,712-module environment, including transitive imports. All 1,524 local theorem entries were present after replay. The same allowed axioms were reported before and after. |

## Trust boundary

The machine started from an installed Lean distribution, including the compiler and bundled standard library. The initial 137 modules and required external package modules were built from sources with no pre-existing compiled package or project artifacts. The toolchain itself was not bootstrapped. The nine source checkouts used pinned revisions cloned from local Git source repositories without hardlinks. Their Git revisions and clean status were rechecked. All build and replay processes ran inside enforced 18 GiB cgroup limits with swap disabled.

The 140 modules contain 690 explicit transitive axiom checks. The [supplementary verifier](../tools/Audit.lean) checked the stored theorem entries in each file, rejected local axiom entries, compared proof values with the resolved environment and replayed the combined import environment using the same routine as Lean's fresh checker. There were 1,523 distinct local theorem names. The generated equation lemma `Hollow.Diameter.edgeMatrix.eq_1` occurs twice with matching type and value. Counts include private and generated declarations. They do not count separate mathematical discoveries.

Only `propext`, `Classical.choice` and `Quot.sound` appeared in the union of the theorem axiom closures. All recorded successful checks returned zero. Lean's kernel, the checker implementation and their execution environment remain part of the trust base. A second independent kernel implementation was not used. The prose, literature comparison and interpretation of geometric definitions require mathematical judgment. There is no claim of external peer review.

The input archive SHA-256 was `0c440efef73e0d39e9d9f171bfd63438b9c2544b6fe7816f7fc97f2ff991c6d5`. An early launch stopped before the cold build because of shell argument expansion. During development of the separate projection supplement, Lean rejected an ambiguous name. Both issues were fixed before the successful runs recorded here. No incoming proof was changed.
