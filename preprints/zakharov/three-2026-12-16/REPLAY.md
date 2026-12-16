# Verifying the private point bound

[Argument and hypotheses](README.md) · [24 additions](evidence/additions.txt) · [Focused build](evidence/ThreePrivate.log) · [Dependency plan](lean/plan.log) · [Incremental kernel replay](evidence/delta.log)

Extract the [source archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/three-2026-12-16/reproduction.zip) for all 438 project modules, pinned versions, licences, checksums and replay tools. The repository displays the 24 additions and the evidence. The endpoint [Zakharov.Lattice.private_site_cap](lean/TetraStereo/Combinatorics/ThreePrivate.lean#L28) depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Its geometric hypotheses are explicit.

## Checks performed

The focused build selected 438 of the 761 available project modules under a 4 GiB process group limit with swap disabled. For the isolated replay we verified the source files, toolchain, build fingerprints and presence of compiled artifacts. We compared 414 sources and their compiled objects byte for byte with the corresponding files in the [previous 424-module kernel replay](https://github.com/graviterra/mathematics/blob/97c2d93739ed0e2c7dc31017b34175dd1c74ee56/preprints/zakharov/two-2026-12-16/evidence/kernel.log). We replayed the 24 additional modules with Lean’s kernel under a 5 GiB limit with swap disabled. The full replay command below checks all 438 together.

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
