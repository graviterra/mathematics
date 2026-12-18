# Replaying the dimension-six package

Use Lean 4.28.0, the supplied Lake pins and Python 3.11 or later. Work in a new directory extracted from the archive. Keep the source names intact and reuse a matching prepared Mathlib cache when available. The archive omits external packages and compiled objects. Fetching or compiling dependencies may take substantial time and memory.

The bounded helper reads tracked files. Create a local index in the extracted directory and inspect the selection before starting any build.

```sh
git init -q
git add TetraStereo
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.ZakharovSix \
  --module TetraStereo.Combinatorics.ZakharovSixWithFive \
  --module TetraStereo.Combinatorics.ZakharovSixWithSwitching
```

Compare with the [recorded plan](../checks/public-plan.txt). The three targets select 548 of the 551 source modules in the library. Use an aggregate process-tree memory limit covering Lake, Lean and all descendants. A thread limit alone is insufficient. On Linux with user systemd and cgroup memory accounting, the following command checks the scope before starting. If the limit cannot be enforced, stop before building. Avoid a whole-library build.

```sh
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  bash -ec '
    d=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
    test "$(cat "$d/memory.max")" = 8589934592
    test "$(cat "$d/memory.swap.max")" = 0
    export LEAN_NUM_THREADS=1
    exec python3 -B tools/build_lean_project_bounded.py \
      --module TetraStereo.Combinatorics.ZakharovSix \
      --module TetraStereo.Combinatorics.ZakharovSixWithFive \
      --module TetraStereo.Combinatorics.ZakharovSixWithSwitching
  '
```

After the build, use the same enforced scope for the checks below. The first command repeats the entry-point assertions against the built dependencies. The second replays only the named modules from their imports.

```sh
set -e
for suffix in WithFive WithSwitching ""; do
  lake env lean -DwarningAsError=true "TetraStereo/Combinatorics/ZakharovSix$suffix.lean"
done
lake env leanchecker -v \
  TetraStereo.Combinatorics.ZakharovSixSigns \
  TetraStereo.Combinatorics.ZakharovSixFourFacets \
  TetraStereo.Combinatorics.ZakharovSixBinaryFaces \
  TetraStereo.Combinatorics.ZakharovSixPyramidCover \
  TetraStereo.Combinatorics.ZakharovSixSignRatios \
  TetraStereo.Combinatorics.ZakharovSixSignSquare \
  TetraStereo.Combinatorics.ZakharovSixEscape \
  TetraStereo.Combinatorics.ZakharovSixWithFive \
  TetraStereo.Combinatorics.ZakharovSixWithSwitching \
  TetraStereo.Combinatorics.ZakharovSix
```

The [kernel assertion](../TetraStereo/KernelOnly.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. See [the ledger](papers/zakharov-descent/FORMALIZATION.md) for the mathematical assumptions in the checked statements. The build helper is included for this local replay. Optional external evidence services used by the full development project are outside the package.
