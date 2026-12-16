# Checking the five-point bound

[Results](README.md) · [Complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/kernel-2026-12-15/reproduction.zip) · [Exact plan](lean/plan.log) · [Fourteen additional modules](evidence/additions.txt)

In a Mathematics checkout, verify the archive before extracting it.

```bash
sha256sum --check verification/records/zakharov-kernel.sha256
```

The GitHub directory displays the fourteen additional Lean files. Use the extracted ZIP for replay. It includes the 544 inherited project modules, all fourteen additions, the build helper, dependency pins, notices and logs. Its checksums cover all included files except the manifest itself.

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

The target is `TetraStereo.Combinatorics.ShortKernelFive`. The [focused build](evidence/combined.log) compiled all fourteen additions in isolation. We verified the sources and transitive build fingerprints of its 544 cached dependencies against the [rigidity edition](https://github.com/graviterra/mathematics/tree/4e07b6ad17e7ecd524cc38854d969c3a7cfe19b9/preprints/zakharov/rigidity-2026-12-15). We also compared all 544 reused compiled modules byte for byte.

The kernel inventory consists of four disjoint passes. The [first 506 modules](evidence/base-kernel.log), [next 29](evidence/axes-kernel.log) and [next nine](evidence/rigid-kernel.log) were checked in preceding editions. The [final fourteen](evidence/kernel.log) were replayed after checking the inventory. Together they cover exactly the 558 project modules in the plan. The commands above rerun the full closure.

There are 1,146 kernel-only assertions, including 24 in these fourteen files. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The final theorem uses no assumption that a 48-point chart is impossible.
