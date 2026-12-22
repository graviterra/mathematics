# Reproduce the prime-ring proof

[Download the source archive](reproduction.zip) · [Axiom output](evidence/axioms.txt) · [Selected sources](evidence/sources.sha256) · [Release checksum](../../../verification/records/ring-order-twelve.sha256)

The archive contains the 612 local Lean modules used by the named target. It includes the 490 modules of the prior direction release unchanged and 122 additions. The recorded workspace plan selected 612 of 714 local modules. The smaller extract has the same selected names. Its full project count is 612. The build used a warm dependency cache. Independent kernel replay covered all 122 additions in three batches. Earlier replay evidence is preserved with the [direction release](../2026-12-16/direction/REPLAY.md).

## Prerequisites

Use Linux with a user systemd manager and delegated cgroup v2 memory controls, Lean and mathlib v4.28.0, Git, Python 3 and Bash. Supply prewarmed dependencies matching the pinned `proof/lake-manifest.json` at `proof/.lake/packages`. They are excluded from the zip. Read `proof/AGENTS.md` and `proof/docs/BUILDING.md` first. The included `scope` checks the 5 GiB aggregate memory limit, zero swap and a one-hour runtime limit. Split a long run into resumable invocations with the same target if needed. Do not use an umbrella build or `lake exe`.

## Check a fresh extraction

Run from the directory containing `SHA256SUMS` inside the extracted archive. The helpers use the Git file inventory. Only initialize Git in a fresh copy.

```bash
set -euo pipefail
sha256sum --check --quiet SHA256SUMS
cd proof
sha256sum --check --quiet ../evidence/sources.sha256
git init -q
git add --intent-to-add TetraStereo tools validation
python3 -B tools/repository_index.py --check
target=TetraStereo.Combinatorics.FourLawPublication
python3 -B tools/build_lean_project_bounded.py --check --module "$target" > local.plan
diff -u ../evidence/target.plan local.plan
head -n 2 local.plan
tail -n 8 local.plan
```

Inspect this plan. The last module is the named publication target. Build only under the verified process-tree limit.

```bash
bash scope python3 -B tools/build_lean_project_bounded.py --module "$target" > local.log 2>&1
grep 'FourLawPublication.lean:.*depends on axioms' local.log
for batch in base new final
do
  mapfile -t modules < "../evidence/$batch.list"
  bash scope lake env leanchecker -v "${modules[@]}" > "$batch.log" 2>&1
  grep '^replaying ' "$batch.log" | sort > "$batch.actual"
  grep '^replaying ' "../evidence/$batch.replay" | sort > "$batch.expected"
  diff -u "$batch.expected" "$batch.actual"
done
sha256sum --check --quiet ../evidence/sources.sha256
```

The replay lists contain 112, 8 and 2 unique names respectively. The distributed receipts retain the resource limits, replayed names and exit status. The workspace scope identifiers are omitted. The build summary retains helper progress and Lake completion lines. Axiom reports join wrapped lines. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay checks compiled declarations. Comparing the statements to the mathematical problem remains a separate task.

The manuscript can be typeset independently from its source directory with `tectonic -X compile prime-rings.tex`.
