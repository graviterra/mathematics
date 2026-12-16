# Checking the rigidity theorem

[Results](README.md) · [Complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/rigidity-2026-12-15/reproduction.zip) · [Exact plan](lean/plan.log) · [Nine additional modules](evidence/additions.txt)

In a Mathematics checkout, verify the archive before extracting it.

```bash
sha256sum --check verification/records/zakharov-rigidity.sha256
```

The GitHub directory displays the nine additional Lean files. Use the extracted ZIP for replay. It includes the 535 inherited project modules, all nine additions, the build helper, dependency pins, notices and logs. Its checksums cover all included files except the manifest itself.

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

The target is `TetraStereo.Combinatorics.ShortLastSix`. The [focused build](evidence/combined.log) compiled the nine additions in an isolated copy of the exact source closure. Its 535 cached dependencies were verified against the [eleven-size comparison](https://github.com/graviterra/mathematics/tree/fa0330a4c7c9a71ddcfa0242e7da628e70367eea/preprints/zakharov/axes-2026-12-15) by source comparison and transitive build fingerprints.

The declaration replay consists of three disjoint passes. The [first 506 modules](evidence/base-kernel.log) and [next 29 modules](evidence/axes-kernel.log) were checked in the preceding editions. The [last nine](evidence/kernel.log) were checked after verifying the full inventory and confirming that the 535 reused compiled modules matched the previous build byte for byte. The union of these logs matches all 544 modules in the plan. The commands above rerun the whole closure.

There are 1,122 kernel-only assertions, including 26 in this addition. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The arithmetic check used by `triangle_counts` is part of the Lean proof. No external optimization or enumeration result is needed. The theorem `within_five_of_exclusion` has an explicit exclusion hypothesis which remains open.
