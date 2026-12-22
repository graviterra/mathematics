# Reproduce the prime-ring proof

[Download the source archive](reproduction.zip) · [Axiom output](evidence/axioms.txt) · [Selected sources](evidence/sources.sha256) · [Release checksum](../../../verification/records/ring-order-twelve.sha256)

The named target selects 646 local modules. These comprise 490 modules from the [direction release](../2026-12-16/direction/REPLAY.md), 122 from the first twelve-offset draft and [34 new modules](evidence/replay06.list) for the ten- and six-offset proofs. All 646 were independently replayed in this revision. The focused workspace plan selects 646 of 748 local modules. The extracted project contains only that selection. The original three replay receipts are retained for the earlier 122 additions.

## Prerequisites

Use Linux with a user systemd manager and delegated cgroup v2 memory controls, Lean and mathlib v4.28.0, Git, Python 3 and Bash. Supply prewarmed dependencies matching the pinned `proof/lake-manifest.json` at `proof/.lake/packages`. They are excluded from the zip. Read `proof/AGENTS.md` and `proof/docs/BUILDING.md` first. The included `scope` verifies the aggregate 5 GiB memory limit and zero swap. It also requests a one-hour runtime limit. Split a long run into resumable invocations with the same target if needed. Do not use an umbrella build or `lake exe`.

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
target=TetraStereo.Combinatorics.FourLawRingProof
python3 -B tools/build_lean_project_bounded.py --check --module "$target" > local.plan
diff -u ../evidence/target.plan local.plan
head -n 2 local.plan
tail -n 8 local.plan
```

Inspect this plan. The last module must be `TetraStereo.Combinatorics.FourLawRingProof`. The earlier `FourLawPublication` target stops at 612 modules and omits all 34 additions. Build only under the verified process-tree limit.

```bash
bash scope python3 -B tools/build_lean_project_bounded.py --module "$target" > local.log 2>&1
for batch in replay{00..10}
do
  mapfile -t modules < "../evidence/$batch.list"
  bash scope lake env leanchecker -v "${modules[@]}" > "$batch.log" 2>&1
  grep '^replaying ' "$batch.log" | sort > "$batch.actual"
  grep '^replaying ' "../evidence/$batch.replay" | sort > "$batch.expected"
  diff -u "$batch.expected" "$batch.actual"
done
sha256sum --check --quiet ../evidence/sources.sha256
```

Batches 00 and 01 each contain 102 modules. Batches 02 to 05 have 12 each. Batch 06 covers the 34 new modules and batches 07 to 10 contain 90 each. Their disjoint union is exactly the named target and its local dependencies. The build used a warm cache. The final check ran up to four replay batches at a time inside a single verified 5 GiB scope. The loop above runs them sequentially under the same limit. A fresh extraction will compile more modules. The recorded axiom report includes both scanner statements, the cyclic and residue theorems and the two results relating symmetry to the primitive pair test. Batch 06 contains all of these new proof modules. The distributed receipts retain the resource limits, replayed names and exit status. The workspace scope identifiers are omitted. The build summary retains helper progress and Lake completion lines. Axiom reports join wrapped lines. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay checks the compiled local declarations against the pinned imports. The 646 modules exclude external dependencies such as mathlib. Comparing the statements to the mathematical problem remains a separate task.

The manuscript can be typeset independently from its source directory with `tectonic -X compile prime-rings.tex`.
