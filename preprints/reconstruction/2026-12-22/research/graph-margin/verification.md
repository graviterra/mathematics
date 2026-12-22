# Verification and reproduction

**Sharp margins and integer delay under pairwise exclusions**  
Michael J Reale, Ph.D. and ChatGPT Astra · Graviterra

## Scope of the check

Two fresh isolated runs used Lean 4.28.0, the pinned Mathlib cache, a verified 3 GiB aggregate cgroup limit and zero swap. The bounded helper checked each plan before compilation. After compilation, a separate `lake env leanchecker -v` invocation replayed each named local module. The runs completed successfully. Snapshot hashes matched the working sources, and the eleven shared modules were byte-identical across runs.

| Run | Local modules | Selected axiom reports | Memory peak in bytes | Swap peak |
|---|---:|---:|---:|---:|
| Main | 50 | 122 | 573,710,336 | 0 |
| Cover | 17 | 51 | 545,034,240 | 0 |
| Distinct | 56 | 133 | | |

Of the 133 distinct reports, 130 used `propext`, `Classical.choice` and `Quot.sound`, two used `propext` and `Quot.sound`, and one used no axioms. No report indicated a proof placeholder, a native decision axiom or an additional axiom. The separate replay covers the local modules. Lean and the Mathlib imports remain dependencies. Neither the typeset proof text nor the bibliography was mechanically certified.

## Statement map

The files below are relative to `TetraStereo/Replication/`. The main namespace is `Replication.GraphMargin`. Section 7 of the paper describes the main differences between the mathematical text and the implementation.

| Statement | File and entry points |
|---|---|
| Legal scores and all repeated-word prohibitions | `GraphTables.lean` · `Legal` |
| Order optimum, attaining word and normalized distribution | `GraphOrder.lean` · `total_paths`. `GraphOptimum.lean` · `Cheapest`, `Optimal`, `least_word` |
| Theorem 1 | `GraphExtrema.lean` · `graph_extrema`. `GraphMargin.lean` · `graph_mixture`, `graph_delay` |
| Lemmas 2–4 | `GraphTables.lean`, `GraphUniform.lean`, `GraphEdges.lean`, `GraphSeed.lean`, `GraphRation.lean`, `GraphTurn.lean`, `GraphNormal.lean` |
| Figure 1 | `GraphPentagon.lean` · `Pentagon.entries`, `Pentagon.lower`, `Pentagon.example_value` |
| Lemma 5 and Theorem 6 | `DelayTriangleActive.lean` · `activation_rows`. `SplitFlow.lean` · `SplitFlow.rank`. `SplitBound.lean` · `delay_cut_bound`, `delay_cut_packing` |
| Corollary 7 | `DelayBasic.lean` · `bipartite_delay`. `SplitExact.lean` · `odd_cycle_delay` |
| Lemma 8 and Theorem 9 | `SplitDense.lean` · `delay_potential`, `delay_dense`. `SplitHeavy.lean` · `heavy_edge_delay` |
| Theorem 10 | `SplitDichotomy.lean` · `order_iff_bounded`, `order_iff_priced`, `cone_amplification` |
| Theorem 11 | `DelayCover.lean` · `DelayCover.realization`. `DelayTrade.lean` · `DelayCover.trade_iff`, `DelayCover.unrestricted_iff` |

The formal set of allowed probe types includes the empty type. With a nonempty rival set that type has no probability vector and no strict winning word. It therefore has no effect on the stated extrema. The formal absolute-target result additionally covers target zero. The general unrestricted equality is a proposition used in an equivalence.

## Checking the archive

Run the commands from the extracted `graph-margin` folder. The archive contains source snapshots, module lists in replay order, plans, build and kernel logs, and the deduplicated axiom reports.

```bash
sha256sum --check --quiet SHA256SUMS
sha256sum --check --quiet evidence/All.sources.sha256
wc -l evidence/All.sources.sha256 evidence/Axioms.log
```

## Replaying the mathematics

Use a prepared TetraStereo checkout with matching `lean-toolchain` and `lake-manifest.json`, the cached Mathlib object files, the bounded build helper and a systemd user manager. The helper used for this record had SHA-256
`193d48439b501ca2d440eb390e82851baffd589d9773cfe63822ebe03d999f1c`.
Read the checkout's `docs/BUILDING.md` first. Set `root` to the checkout's absolute path. In Bash, inspect both plans.

```bash
set -euo pipefail
root=/absolute/path/to/TetraStereo
for group in Main Cover; do
  mapfile -t modules < "evidence/$group.modules.txt"
  bash replay.sh "$root" "${modules[@]}"
done
```

After inspecting the plans, run the checked modules sequentially in the same shell.

```bash
for group in Main Cover; do
  mapfile -t modules < "evidence/$group.modules.txt"
  bash replay.sh "$root" --run "${modules[@]}"
done
```

The driver creates a new isolated directory under the checkout's `tmp/` for each invocation. It checks that the named dependency closure is complete and verifies the aggregate memory limit inside the scope before building. The external helper and the Lean and Mathlib caches are not bundled. A successful run ends with a verified module count and compares all copied sources to the supplied files.
