# Checking the ideal tests

[Results](README.md) · [Source archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/ideal-tests-2026-12-15/reproduction.zip) · [Exact dependency plan](lean/plan.log) · [Kernel log](evidence/kernel.log)

## Reproduce the proofs

In a Mathematics checkout, verify the ZIP before extracting it.

```bash
sha256sum --check verification/records/zakharov-ideal-tests.sha256
```

The GitHub folder displays the ten additional Lean modules. **Use the extracted ZIP for replay.** It includes all 506 project sources, the dependency pins, notices, build helper and logs. Its internal checksums exclude only the manifest itself.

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

* The proof combines the 470 project modules from the [dimension-five theorem](https://github.com/graviterra/mathematics/tree/6c64d0fce0300a42effd6cc60604ab2708399fa7/preprints/zakharov/2026-12-15) with 26 additional dependencies from the [bounded tests](https://github.com/graviterra/mathematics/tree/fc9520199147524e11645b17c2876492e3c99940/preprints/zakharov/bounded-tests-2026-12-15) and ten new modules. The inherited sources were compared byte for byte with those editions.
* We verified the cached 470-module proof against its source and build fingerprints. The [first focused build](evidence/sources.log) compiled 33 further modules. The [combined build](evidence/combined.log) compiled the final three sources, including the Frobenius criterion and the application of the dimension-five theorem. Historical logs mention a larger working inventory. Their selected targets and the distributed plan have the same final dependency closure.
* The kernel pass checked source bytes, transitive build fingerprints and the exact inventory of compiled project modules before replaying the declarations. The full closure has 981 kernel-only assertions, 34 in the ten new modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
* These checks prove the equivalences and the bounds with their stated inputs. They do not evaluate the product at 43 or search for an extremizer. The proof does not depend on the separate proposed reduction to a univariate system.
