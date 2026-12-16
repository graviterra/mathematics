# Verifying the one-exception theorem

[Argument and hypotheses](README.md) · [41 modules beyond the preceding target](evidence/additions.txt) · [Focused build](evidence/CubicResult.log) · [Dependency plan](lean/plan.log) · [Incremental kernel replay](evidence/delta.log)

Extract the [source archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/interior-2026-12-16/reproduction.zip) for all 479 project modules, pinned versions, licences, checksums and replay tools. The repository displays the additional modules and the evidence. The endpoint [Zakharov.Lattice.private_exception](lean/TetraStereo/Combinatorics/CubicResult.lean#L40) depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Its geometric hypotheses are explicit.

## Checks performed

The focused build selected 479 of 801 available project modules under a 4 GiB process group limit with swap disabled. The isolated check matched the source files, toolchain, build fingerprints and presence of compiled artifacts. All 438 sources and compiled objects common to the [preceding proof](https://github.com/graviterra/mathematics/blob/3fac8c4c3d3906b5c8e674b260fdba06ef0e03e9/preprints/zakharov/three-2026-12-16/REPLAY.md) matched byte for byte. Lean’s kernel replayed the 41 additional modules under a 5 GiB limit with swap disabled. The command below allows a fresh check of all 479.

## Reproduce

Use Linux, Bash, Git, Python 3.11 or newer, user systemd, cgroup memory controls and the pinned Lean toolchain. Set `CACHE_ROOT` to a checkout with matching Lake files, toolchain and compiled Mathlib dependencies. Check the archive contents and inspect the plan first.

```bash
sha256sum -c SHA256SUMS
bash lean/replay.sh "$CACHE_ROOT"
```

To build the focused target and replay it in a fresh directory, run the following from the same extracted directory.

```bash
set -euo pipefail
log=$(mktemp)
bash lean/replay.sh "$CACHE_ROOT" --run | tee "$log"
project=$(sed -n '1s/^Isolated directory //p' "$log")
bash lean/recheck.sh "$project"
```
