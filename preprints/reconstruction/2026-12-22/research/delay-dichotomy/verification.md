# Verification and reproduction

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**22 new Lean modules and 15 earlier dependencies** compiled in isolated projects with Lean 4.28.0. Each of the 37 distinct local modules passed independent kernel replay with `leanchecker -v`. The four overlapping runs produced 84 distinct axiom reports, including 44 in the new modules. They used only subsets of `propext`, `Classical.choice` and `Quot.sound`. No report contained a proof placeholder or a native computation axiom.

| Run | Local modules | Axiom reports | Peak memory in bytes | Peak swap |
|---|---:|---:|---:|---:|
| Split | 7 | 21 | 498,171,904 | 0 |
| Dichotomy | 12 | 36 | 495,591,424 | 0 |
| Cycles | 23 | 54 | 570,507,264 | 0 |
| Dense | 22 | 52 | 492,924,928 | 0 |

**Split** checks rounding from a simultaneous split and the greedy loss bound. **Dichotomy** checks the two table extensions, path reversal, amplification and equivalences. **Cycles** checks the cut bound, packing theorem, degree-two construction and exact arbitrary-weight odd cycles. **Dense** checks the path-count comparison, the geometric sum, and exactness for a clique with one heavier edge.

The exact delay theorems compare the constructed order against every legal winning word. A finite probe set is arbitrary, and legality includes repetitions. Neither result assumes equal positive entries within a row. The general dichotomy is a disjunction, so its kernel check does not settle which alternative holds.

## Export

The archive contains the 37 Lean source files, the pinned dependencies, a minimal Lake file, a replay driver, these notes and an evidence directory. The evidence includes each topological plan, source digest list and build and replay log. The file `evidence/Axioms.log` deduplicates the axiom reports. Each selected source was compared with the live file after replay and checked against the exported bytes. The archive excludes build objects and the Mathlib cache.

## Reproduction

Use a prepared TetraStereo checkout with matching pins, a populated Mathlib object cache, the repository bounded build helper and an available systemd user manager. Read its build instructions. The helper used for these runs had SHA-256 `193d48439b501ca2d440eb390e82851baffd589d9773cfe63822ebe03d999f1c`. From inside the extracted package set `root` to that checkout's absolute path. Run each plan before its verification.

```bash
set -euo pipefail
sha256sum --check --quiet MANIFEST.sha256
for group in Split Dichotomy Cycles Dense; do
  mapfile -t modules < <(sed -E 's|^.*/([^/]+)\.lean$|\1|' "evidence/$group.sources.sha256")
  bash replay.sh "$root" "${modules[@]}"
  bash replay.sh "$root" --run "${modules[@]}"
done
```

The driver copies just the requested sources into a fresh project, verifies the selected dependencies, and confirms the aggregate 3 GiB limit and zero swap before invoking the bounded helper. Each replay checks the axiom reports, selected modules and source hashes. The imported Lean and Mathlib installations are prerequisites and were outside the local replay.

[Research note](README.md) · [Amplification proof](amplification.md) · [Counting proofs](bounds.md)
