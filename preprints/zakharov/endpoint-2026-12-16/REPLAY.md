# Verifying the upper bounds in dimensions five and four

[Argument](README.md) · [Focused build](evidence/EndpointResult.log) · [Dependency plan](lean/plan.log) · [93 additional modules](evidence/additions.txt) · [Kernel replay](evidence/delta.log)

The [complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/endpoint-2026-12-16/reproduction.zip) contains the 572 project modules for the selected target, the pinned Lean 4.28.0 project files, licences, checksums and replay tools. The repository displays the additional modules and evidence. The [interval theorem](lean/TetraStereo/Combinatorics/EndpointResult.lean#L37) and [four-dimensional upper bound](lean/TetraStereo/Combinatorics/NarrowBound.lean#L138) have no hypotheses and use only propext, Classical.choice and Quot.sound.

## Checks performed

The focused build selected 572 of 858 project modules under an aggregate 4 GiB limit with swap disabled. We checked the isolated project’s sources, toolchain, build fingerprints and compiled artifacts. All 479 sources and compiled Lean objects shared with the [preceding target](https://github.com/graviterra/mathematics/blob/1ee6bf567fbf58684cfd44bb08333716c874bc4d/preprints/zakharov/interior-2026-12-16/REPLAY.md) matched byte for byte. The kernel replay for this release covers the remaining 93 modules under a 5 GiB limit with swap disabled. The instructions below replay all 572 modules from the archive.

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
