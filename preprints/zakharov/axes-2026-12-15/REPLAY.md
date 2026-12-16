# Checking the eleven-size comparison

[Results](README.md) · [Complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/axes-2026-12-15/reproduction.zip) · [Exact dependency plan](lean/plan.log) · [29 additional modules](evidence/additions.txt)

In a Mathematics checkout, verify the archive before extracting it.

```bash
sha256sum --check verification/records/zakharov-axes.sha256
```

The GitHub directory displays the 29 modules added to the previous proof closure. Use the extracted ZIP for replay. It also contains the 506 inherited Lean modules, build helper, dependency pins, notices and logs. Its checksums cover all included files except the manifest itself.

## Reproduce the proofs

Use Linux with cgroup v2, user systemd scopes, Git, Bash, Python 3.11 or newer, Lean 4.28.0 and a populated Mathlib cache. Set `CACHE_ROOT` to a prepared checkout with the same `lean-toolchain`, `lakefile.lean` and `lake-manifest.json`, a populated `.lake/packages` and a writable `tmp/`. Run these commands from the root of the extracted ZIP.

```bash
sha256sum --check --quiet SHA256SUMS
bash lean/replay.sh "$CACHE_ROOT"
```

Review the printed plan. The next command repeats the plan check in another fresh project, then requests just the final theorem module under an enforced 4 GiB aggregate limit and zero swap. The kernel pass separately enforces 5 GiB and zero swap.

```bash
set -euo pipefail
log=$(mktemp)
bash lean/replay.sh "$CACHE_ROOT" --run | tee "$log"
project=$(sed -n '1s/^Isolated directory //p' "$log")
bash lean/recheck.sh "$project"
```

## What was checked for this edition

1. We compared each of the 506 inherited Lean files byte for byte with the [previous edition](https://github.com/graviterra/mathematics/tree/e5278cd567ad6f15d209144988f5c4e8eb2d02b3/preprints/zakharov/ideal-tests-2026-12-15). Its [kernel replay](evidence/base-kernel.log) covered those 506 modules.
2. In an isolated project containing only the 535 source modules in the plan, we retained those 506 compiled modules and checked their transitive build fingerprints. The [focused build](evidence/combined.log) compiled all 29 additions from source. The only requested target was `TetraStereo.Combinatorics.ShortLastFive`.
3. We checked the complete source, fingerprint and compiled-module inventories. The [additional kernel pass](evidence/kernel.log) ran Lean’s checker on each of the 29 additions. The two replay inventories are disjoint and their union matches the exact plan. The replay commands above rerun the entire closure.
4. The sources have 1,096 kernel-only assertions, including 115 in the additional modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The numerical comparison through dimension four and the size window in dimension five are proved before importing the qualitative dimension-five result for the ideal tests.

The package checks theorem statements with the displayed cutoff. It does not enumerate the possible configurations at the eleven sizes or evaluate any obstruction product.
