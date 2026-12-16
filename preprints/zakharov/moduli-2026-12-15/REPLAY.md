# Checking the results for composite moduli

[Results](README.md) · [Complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/moduli-2026-12-15/reproduction.zip) · [Exact plan](lean/plan.log) · [Twenty-three additional modules](evidence/additions.txt)

In a Mathematics checkout, verify the archive before extracting it.

```bash
sha256sum --check verification/records/zakharov-moduli.sha256
```

The GitHub directory displays the twenty-three additional Lean files. Use the extracted ZIP for replay. It includes the 558 inherited project modules, all twenty-three additions, the build helper, dependency pins, notices and logs. Its checksums cover all included files except the manifest itself.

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

The [focused build](evidence/combined.log) targeted `TetraStereo.Combinatorics.ShortLinkQuery` and compiled all 23 additions. The previous [equation transfer edition](https://github.com/graviterra/mathematics/tree/3cfeb2e1842e0dd341e35763dad573bf2d87f8f5/preprints/zakharov/kernel-2026-12-15/) supplied the other 558 modules. We checked their sources and transitive build fingerprints and compared every reused compiled module byte for byte.

The kernel passes cover disjoint inventories. The [first 506 modules](evidence/base-kernel.log), [next 29](evidence/axes-kernel.log), [next nine](evidence/rigid-kernel.log) and [next fourteen](evidence/transfer-kernel.log) were replayed in preceding editions. The [last 23](evidence/kernel.log) were checked after the isolated build. The union matches exactly the 581 project modules in the plan. The commands above rerun the full closure.

There are 1,214 kernel-only assertions, including 68 in the new modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay checks proofs of the search identities. It does not evaluate the ideal tests in those identities.
