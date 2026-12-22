# Local comparison

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Project](../README.md) · [Build plan](plan.txt) · [Source digests](source.sha256) · [Report](report.json)

* `Graviterra.TensorDetection.finite_recovery`
* `Graviterra.TensorDetection.finite_classification`

The [manifest](../lake-manifest.json) pins Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf with Lean 4.37.1. The TetraStereo bounded helper checked a one-module plan and compiled the proof using cached dependencies in an 8 GiB process group with swap disabled. The proof and Solution builds treated warnings as errors. The independent Challenge uses one deliberate hole per statement.

The [project configuration](../comparator.json) names the permitted axioms and comparison targets. The [local configuration](local.json) invokes NanoDa and con-ron alongside Lean. The statement comparison, axiom check and three kernel checks succeeded. Build and export stages appear as skipped in the report because we ran those stages separately before passing the exports to Comparator. The [export digests](exports.sha256) identify the two files. Reproducing them requires the export and verification tools on the executable search path. Raw exports are omitted.

## Reproducing the comparison

Use an isolated checkout with the pinned libraries available. In the parent TetraStereo workspace, follow its build limits, preflight the module selection with the bounded helper, and keep the entire build and comparison in an aggregate memory scope. Once the proof module has been compiled, the following commands run from the project root.

```bash
set -euo pipefail
lake build Challenge.lean
lake --wfail build Solution.lean
targets="Graviterra.TensorDetection.finite_recovery Graviterra.TensorDetection.finite_classification Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
for module in Challenge Solution; do
  lake env leanexport "$module" -- $targets > "$module.export"
done
lake comparator --config verification/local.json \
  --challenge-from-export Challenge.export \
  --solution-from-export Solution.export --json > local-report.json
```

The comparison checks the specified declarations. It cannot establish manuscript fidelity, historical priority or registry acceptance.
