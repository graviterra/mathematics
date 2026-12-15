# Reproducing the empty-simplex study

Run the examples from the directory holding [the manuscript](manuscript.pdf). The ZIP extracts to `empty-simplices-2026-12-15/`. It contains the same study files as this directory except for the ZIP itself. To verify a download against the repository use the [archive checksum](https://github.com/graviterra/mathematics/blob/main/verification/records/empty-simplices.sha256). The internal manifest covers the unpacked files other than itself.

## The two counting functions and the numerical bounds

Use Python 3.11 or newer, the standard library, Bash, GNU coreutils and `diff` (GNU diffutils). These checks work offline.

```bash
set -euo pipefail
sha256sum -c --quiet SHA256SUMS
python3 -B verification/check_dilations.py | diff -u verification/dilations.log -
python3 -B verification/check_capacity.py | diff -u verification/capacity.log -
```

Success gives no differences. The [dilation replay](verification/check_dilations.py) checks the four [coordinate examples](data/coordinates.json), including the two counts 38,778 and 38,781. It also exercises the rank, incidence, layered sum and mixed-group calculations. The [capacity replay](verification/check_capacity.py) encloses reciprocal logarithms with rational arithmetic and tests the marker construction at odd primes below 500. Its default mode takes the mask totals as inputs.

## Optional verification of the mask data

The full mode reads an external [Bersenev artifact](https://proofxiv.org/papers/7e4009e9-e692-4d22-9192-72e55d93dbdf). It checks the SHA-256 digest before parsing the rows. It executes no code from the download. The download uses `curl`. An existing copy with the same digest works offline.

```bash
set -euo pipefail
digest=a576b1fa19e8290b0d24676739d94965c6cc640a03d70bc3ea3c2dfc85b9a639
scratch=$(mktemp -d)
curl -fLsS "https://files.proofxiv.org/api/v1/artifacts/$digest" -o "$scratch/masks.txt"
python3 -B verification/check_capacity.py --artifact "$scratch/masks.txt" |
  diff -u verification/capacity-full.log -
```

The checker tests local rotations, pair and triple exclusions, the expanded mask counts and all 4⁹ profiles obtained by reducing the 2²⁷ assignments of lengths 4 and 5 by cyclic symmetry. Each profile represents the number of long positions in each of nine triples. The unique maximizing count vector has one long position in every triple. The code uses exact integer comparisons of growth bases. These tests concern one construction. The external results of Qian and Donahue use separate inputs.

## The Lean entry point

The package includes every local import of [EmptySimplexResults](lean/TetraStereo/Combinatorics/EmptySimplexResults.lean) and a copy of the bounded helper. The replay uses Lean 4.28.0 and the dependencies in [the lockfile](lean/lake-manifest.json), including Mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The downloaded archive omits compiled dependencies and the Lean toolchain.

Use a Linux machine with a writable scratch area, Git, Python, Bash, GNU coreutils, `awk`, `grep`, `flock`, the pinned Lean toolchain with Lake, and a systemd user manager with cgroup v2 memory and swap control. Prepare a directory with the three files `lean/lean-toolchain`, `lean/lakefile.lean`, `lean/lake-manifest.json` at its root and the matching populated `.lake/packages` directory. Mathlib and its dependencies must already have compiled imports there. An existing cache with these three matching files also works. No other Graviterra sources are required.

For example, with an existing cache, set `packages` below to the absolute path of its `.lake/packages`. This makes a temporary project root pointing at the same dependencies.

```bash
set -euo pipefail
packages=/absolute/path/to/.lake/packages
cache=$(mktemp -d)
mkdir -p "$cache/.lake"
cp lean/{lean-toolchain,lakefile.lean,lake-manifest.json} "$cache/"
ln -s "$packages" "$cache/.lake/packages"
bash lean/replay.sh "$cache"
```

Read the printed [plan](lean/plan.log). The script checks it byte for byte and requires exactly 51 local modules. With the same `cache` variable, run the single selected target.

```bash
bash lean/replay.sh "$cache" --run
```

Each invocation creates a fresh local project under `$cache/tmp/`. The script prints its location, recomputes the plan, and takes a lock for that cache root before compilation. The aggregate limits are 4 GiB memory, zero swap and 12 minutes. It stops if the limits cannot be established. The [recorded run](verification/lean-build.log) omits ephemeral directory and scope names. Timing and peak memory vary by machine.

There are 30 assertions in the entry file and 198 across the selected files, including repeated checks. The [assertion command](lean/TetraStereo/KernelOnly.lean) permits only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. Section 10 and the [review notes](AUDIT.md) describe the scope of the formalization.

## Rendering the paper

The [single LaTeX source](manuscript.tex) includes its bibliography. Running `tectonic manuscript.tex` in a scratch copy produces a PDF. Fonts, metadata and engine versions can affect the bytes. Use the supplied PDF and manifest for exact archival comparison.
