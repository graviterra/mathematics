# Checking the two manuscripts

The [64 target modules](lean/targets.txt) and their local dependencies form a [631-file Lean selection](lean/modules.txt). The selected targets passed bounded builds in the research checkout, with an aggregate limit of 4 GiB and no swap for each build group. Those files contain 282 `assert_kernel_only` commands and 20 executable guards. The [kernel check](lean/TetraStereo/KernelOnly.lean) permits only `propext`, `Classical.choice` and `Quot.sound` among the transitive axioms of a named declaration. Guards check examples. The manuscripts and citations received separate adversarial review by AI agents. These checks do not constitute independent peer review or a clean-room rebuild.

## Check the download

In the directory containing this file, run

```sh
sha256sum --check SHA256SUMS
(cd lean && sha256sum --check checked-targets.sha256)
```

The first list covers the files inside the archive except itself. The second records the research source hashes matched to successful build logs. The [external checksum record](https://github.com/graviterra/mathematics/blob/main/verification/records/ring-readings.sha256) also covers the ZIP.

## Inspect the plan

The package uses Lean and Mathlib 4.28.0, Python 3.11 or later, and the [Stereolib build helper](https://github.com/graviterra/stereolib/tree/452741386ae0ef5ca98aca98d3e3124fd1dfd92c/tools). Dependencies and compiled caches are external. The helper discovers source modules through the Git index. If you extracted the archive into a new directory outside a Git checkout, run these commands from the directory containing this guide first.

```sh
(cd lean && git init && git add TetraStereo)
```

In either case, inspect the plan before building. Run the following in a shell from the directory containing this guide.

```sh
cd lean
target=TetraStereo.Combinatorics.UniversalMolJointRenamePolarMetric
python3 -B tools/build_lean_project_bounded.py --check --module "$target"
```

Check that the intended module appears in the output. The [arithmetic](one-base-for-every-ring.md) and [measurement](what-an-optimal-reading-must-forget.md) guides link each result to its Lean module. Other starting points include `UniversalMolJointRenameThreshold`, `UniversalMolJointRenameLaw`, `UniversalMolJointRenameOptimum` and `UniversalMolJointRenameGraphFourTransition`. Substitute the desired final component of the target and inspect its plan separately.

## Replay a target

Use an enforced aggregate limit on the entire process tree, including the helper, Lake, Lean, compilers and linkers. If the host cannot enforce that limit, stop after planning. On Linux with the user systemd manager and an enforced memory controller, the following continues in the same shell.

```sh
systemd-run --user --scope \
  --property=MemoryMax=4G --property=MemorySwapMax=0 \
  python3 -B tools/build_lean_project_bounded.py --module "$target"
```

The limit used here may be insufficient for fetching and compiling uncached third-party dependencies on a new host. The helper serializes local modules but does not enforce the memory limit itself. Only the selected local imports are supplied. The original Lake configuration also names an executable outside this selection. Avoid whole-library and executable builds.

For the manuscripts the two LaTeX sources use Tectonic, Liberation Serif, DejaVu Sans Mono and Lato. Adjust the Lato directory in the font declarations for your installation. The supplied PDFs are the reviewed renderings.
