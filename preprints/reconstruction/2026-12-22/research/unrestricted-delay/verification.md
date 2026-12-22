# Verification record

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

All **29 new Lean modules** and **10 existing dependencies** compiled from isolated source copies. The pinned toolchain is Lean 4.28.0. Every local module was independently replayed by `leanchecker -v`. The runs below overlap. The union contains 39 distinct modules and 89 distinct axiom reports, including 50 reports from the new modules. All 89 list exactly `propext`, `Classical.choice` and `Quot.sound`.

| Run | Modules | Distinct reports in run | Peak memory in bytes | Peak swap |
|---|---:|---:|---:|---:|
| Joint | 30 | 66 | 668,286,976 | 0 |
| Gap | 15 | 40 | 490,811,392 | 0 |
| Cover | 17 | 51 | 548,167,680 | 0 |

**Joint** includes the weighted activation lemma, two-row inequality, joint bound, exact examples, and the auxiliary [minimum-gain reduction](TetraStereo/Replication/DelayScale.lean). The latter keeps the rescaled row totals and is independent of the exact delay proof. **Gap** checks the triangle obstruction to the prefix inequalities alone. **Cover** checks the exact marking criterion and the bound on the number of distinct words in an integer witness.

The proofs use the actual [score-table definition](TetraStereo/Replication/GraphTables.lean). They include repeated probes. They use no equal-gain assumption. The 3-sun counterexample concerns a proposed necessary-condition proof. No counterexample to the equality of the unrestricted minimum and the order minimum was found. No general proof, exhaustive graph search, publication priority or external review is claimed.

## Reproduction

The exported archive includes the Lean sources, dependency pins, a minimal Lake file, the replay driver and an evidence directory. The per-run files record the topological plan, source digests and combined compilation and replay log. The archive also includes a deduplicated list of axiom reports and a manifest. Compiled objects and the Mathlib cache are excluded.

Use a prepared TetraStereo checkout with the matching pins, Mathlib object cache, repository bounded helper and a working systemd user manager. Read its build instructions first. The helper used here had SHA-256 `193d48439b501ca2d440eb390e82851baffd589d9773cfe63822ebe03d999f1c`. From the extracted package set `root` to the checkout's absolute path. Verify the contents, inspect each plan, then run the checked modules.

```bash
set -euo pipefail
sha256sum --check --quiet MANIFEST.sha256
for group in Joint Gap Cover; do
  mapfile -t modules < <(sed -E 's|^.*/([^/]+)\.lean$|\1|' "evidence/$group.sources.sha256")
  bash replay.sh "$root" "${modules[@]}"
  bash replay.sh "$root" --run "${modules[@]}"
done
```

Each plan uses a fresh temporary project. The driver checks the dependency selection before the build, confirms a 3 GiB aggregate memory limit and zero swap inside the scope, runs the bounded helper and replays the selected modules. It checks the axiom reports and compares the final sources with the original snapshot. Only local modules in these plans were replayed. The imported Lean and Mathlib installations are prerequisites.

[Research overview](README.md) · [Counting proof](counting.md)
