# Rechecking the benzene and fused-ring proofs

The [Lean directory](lean/) contains 30 selected modules and their 190 local dependencies. The 220 files retain their original import paths. The [target manifest](lean/checked-targets.sha256) records the exact bytes of each selected module matched to a successful bounded build. Those modules contain 152 declarations checked with [`assert_kernel_only`](lean/TetraStereo/KernelOnly.lean). The check allows only the standard principles `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom dependencies of a named declaration. Several checks can cover different parts of a single argument.

The new proofs use the development checkout with existing cached dependencies. Eight supporting modules are the public Stereolib versions, which differ in comments from the development copies. All 30 selected target files match their local receipts byte for byte. These records cover the checked declarations and their hypotheses. No independent clean-room replay or experimental validation is claimed.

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
sha256sum --check /path/to/resonance/lean/checked-targets.sha256
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolResonanceBenzeneKernel \
  --module TetraStereo.Combinatorics.UniversalMolResonanceBenzoLocal \
  --module TetraStereo.Combinatorics.UniversalMolResonanceIsolateBenzo \
  --module TetraStereo.Combinatorics.UniversalMolResonanceTripleReplay \
  --module TetraStereo.Combinatorics.UniversalMolValenceSpinModes \
  --module TetraStereo.Combinatorics.UniversalMolValenceBenzoMap \
  --module TetraStereo.Combinatorics.UniversalMolValenceBenzoTriples
```

Confirm that the selected modules and their dependencies appear in the plan. The original checks used a 4 GiB aggregate memory limit and zero swap for each process tree. To replay, use the same module selection with the helper in build mode under an enforced aggregate memory limit covering all descendants, as in the Stereolib guide. If the host cannot enforce the limit, stop after planning. The helper may reuse cached dependencies. The target hashes identify the sources, and the kernel checks concern their formal statements under the stated hypotheses.
