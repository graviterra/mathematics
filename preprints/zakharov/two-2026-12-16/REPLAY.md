# Verifying the interval 42 ≤ L(5) ≤ 124

[Argument](README.md) · [14 additions](evidence/additions.txt) · [Focused build](evidence/Bound.log) · [Dependency plan](lean/plan.log) · [Kernel replay](evidence/kernel.log)

The [reproduction archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/two-2026-12-16/reproduction.zip) contains all 424 project sources in the dependency closure, pins, licences, checksums, logs and replay tools. The repository displays the 14 additions alongside the evidence. Extract the archive to reproduce the complete proof.

The endpoint is [Zakharov.Lattice.interval_124](lean/TetraStereo/Combinatorics/TwoBound.lean#L80). Its only axioms are Lean’s standard principles `propext`, `Classical.choice` and `Quot.sound`. Its two numerical bounds have no additional hypotheses. The geometric interpretation and explicit stabilization cutoff are separately linked in the [proof guide](README.md).

## Checks performed

Each focused build selected a single target and its dependencies with a 4 GiB aggregate memory cap and swap disabled. The final build selected 424 of the 737 modules present. The replay directory contained exactly those 424 modules. The check compared source bytes and transitive build fingerprints and checked for the compiled files. The kernel then replayed the built objects under a separate 5 GiB cap, with swap disabled. The archive extraction check compared the full plan and source set. This procedure reused existing compiled dependencies.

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
