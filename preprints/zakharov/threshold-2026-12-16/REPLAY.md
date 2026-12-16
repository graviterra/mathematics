# Checking the two-sided cutoff

[Statement](README.md) · [Proof guide](PROOF.md) · [Exact plan](lean/plan.log) · [60 additional modules](evidence/additions.txt) · [Complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/threshold-2026-12-16/reproduction.zip)

## Evidence

The isolated project contains 712 Lean source modules. The GitHub directory displays the 60 additions and the evidence. The ZIP also includes all 652 inherited source modules, build tools, dependency pins, licences and notices. It excludes compiled caches.

1. The [geometry build](evidence/geometry.log) compiled 60 additions against the [direct descent edition](https://github.com/graviterra/mathematics/tree/fcc04a7f381408adabe294bf94562ca368fc2631/preprints/zakharov/descent-2026-12-15/). Its initial endpoint proved the cutoff and used an explicit label bound in the replacement lemma.
2. The [final build](evidence/combined.log) recompiled the endpoint with the label bound proved internally and added unrestricted replacement above T(630). It requested only `TetraStereo.Combinatorics.ShortExactResult`. The final module includes eight kernel-only assertions. All 712 modules together contain 1,579 such assertions, including 149 in the additions.
3. The [kernel replay](evidence/kernel.log) checks the final proof package. The script first matches every source and build fingerprint, checks the compiled module inventory against the plan, then runs Lean’s checker on the isolated project. It compares the replayed module names with all 712 planned names. This covers the project declarations against the pinned imports. Mathlib and the toolchain are external dependencies.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The logs record aggregate memory limits and peak usage. The kernel check concerns the formal statements. Whether the formulation captures the intended mathematical question is a separate review.

## Verify and reproduce

From the root of a Mathematics checkout, verify the ZIP before extracting it to an empty directory.

```bash
sha256sum --check verification/records/zakharov-threshold.sha256
```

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
