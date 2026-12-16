# Checking the finite reading theorems

[Results](README.md) · [Complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/transport-2026-12-15/reproduction.zip) · [Exact plan](lean/plan.log) · [54 additional modules](evidence/additions.txt)

In a Mathematics checkout, verify the archive before extracting it.

```bash
sha256sum --check verification/records/zakharov-transport.sha256
```

The GitHub directory displays the 54 additional Lean files. Use the extracted ZIP for replay. It includes the 581 inherited project modules, all 54 additions, the build helper, dependency pins, notices and logs. Its checksums cover all included files except the manifest itself.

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

The [focused build](evidence/combined.log) targeted `TetraStereo.Combinatorics.ShortTransportResult` and compiled all 54 additions. The previous [composite-modulus edition](https://github.com/graviterra/mathematics/tree/6aecb2e70498a58c16a8c9f84988e7a265dbf484/preprints/zakharov/moduli-2026-12-15/) supplied the other 581 modules. We checked their sources and transitive build fingerprints and compared every reused compiled module byte for byte.

The kernel passes cover disjoint inventories. The [first 506 modules](evidence/base-kernel.log), [next 29](evidence/axes-kernel.log), [next nine](evidence/rigid-kernel.log), [next fourteen](evidence/transfer-kernel.log) and [next 23](evidence/moduli-kernel.log) were replayed in preceding editions. The [last 54](evidence/kernel.log) were checked after this isolated build. The union matches exactly the 635 project modules in the plan. The commands above rerun the full closure.

There are 1,378 kernel-only assertions, including 164 in the new modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The replay verifies the equivalences and estimates. It does not evaluate the local test on 43 labels, compute the least prime or enumerate the extension field.
