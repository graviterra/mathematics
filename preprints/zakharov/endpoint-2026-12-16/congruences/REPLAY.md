# Checking the congruence argument

[Statement and hypotheses](README.md) · [Five additional modules](evidence/additions.txt) · [Focused build](evidence/CongruentResult.log) · [Isolated plan](lean/plan.log) · [Incremental kernel replay](evidence/delta.log)

The [complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/endpoint-2026-12-16/congruences/reproduction.zip) contains 488 project modules, the Lean 4.28.0 project inputs, verification tools and two exact tables. The focused build used a 4 GiB aggregate limit with swap disabled. All 483 reused source files and compiled Lean objects matched the [interval target](https://github.com/graviterra/mathematics/blob/65cc659c42247960cddaacf00e26168738a0625e/preprints/zakharov/endpoint-2026-12-16/REPLAY.md) byte for byte. Lean’s kernel replayed all five additional modules under a 5 GiB limit with swap disabled. The arithmetic checks on the [two](evidence/two.csv) and [three](evidence/three.csv) common supports are separate from the Lean proofs.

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
