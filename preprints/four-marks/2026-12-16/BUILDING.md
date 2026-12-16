# Rechecking the four-mark theorem

The [Lean directory](lean/) contains 31 ring modules and their 14 local dependencies. The 45 files retain their original import paths. The [target manifest](lean/checked-targets.sha256) records the exact bytes of each ring module matched to a successful bounded build. Those modules contain 141 declarations checked with [`assert_kernel_only`](lean/TetraStereo/KernelOnly.lean). The check allows only the standard principles `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom dependencies of a named declaration. Several checks can cover different parts of a single argument.

## Where to start

* [The simple-lift test and minimum depth](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingExact.lean) combine the forced interior signs with the end-segment tests.
* [The four-mark bijection](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingCount.lean) and [count of labelled heights](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingLifts.lean) distinguish a normalized spatial assignment from a pair of sign words.
* [The traversal](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingTraversal.lean) reads the two rails in cyclic order. [The corner lemma](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingCorner.lean) handles the change of reference depth at a shared endpoint. [The physical interpretation](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingPhysical.lean) identifies a turn with a single depth change of magnitude two after allowing translation.
* [The slide equivalence](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingSlide.lean) and [route lengths](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingRoutes.lean) concern discrete changes between admissible assignments. No claim about continuous motion of a molecule is needed.
* [Counting the undirected moves](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingMoveCount.lean) proves the undirected move count in Section 8. Each legal exchange has exactly one rightward orientation.

## File integrity

From the directory containing this guide, the following commands check the distribution and the recorded target hashes. They do not run a proof checker.

```sh
sha256sum --check SHA256SUMS
(cd lean && sha256sum --check checked-targets.sha256)
```

## Replaying the proofs

Use a matching [Stereolib checkout](https://github.com/graviterra/stereolib) and its [bounded build guide](https://github.com/graviterra/stereolib/blob/main/BUILDING.md). The package includes the [toolchain](lean/lean-toolchain), [Lake configuration](lean/lakefile.lean), [dependency versions](lean/lake-manifest.json) and [software license](lean/LICENSE). The helper and third-party libraries are available separately. The Lake configuration is copied from the full project, which includes executable targets outside this selection.

From the Stereolib root, compare the files with the target manifest and inspect the dependency plan. Replace the example absolute path with the local path to this package.

```sh
sha256sum --check /path/to/four-marks/lean/checked-targets.sha256
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolFluxDepthRingMoveCount \
  --module TetraStereo.Combinatorics.UniversalMolFluxDepthRingPhysical \
  --module TetraStereo.Combinatorics.UniversalMolFluxDepthRingRoutes
```

Confirm that the selected modules and their dependencies appear in the plan. The original checks used a 4 GiB aggregate memory limit and zero swap for each process tree. To replay, use the same module selection with the helper in build mode under an enforced aggregate memory limit covering all descendants, as in the Stereolib guide. If the host cannot enforce the limit, stop after planning. The helper may reuse cached dependencies. The target hashes identify the sources, and the kernel checks concern their formal statements under the stated hypotheses.
