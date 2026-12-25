# Graviterra · Weighted paths, joint margins and integer delay

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 24 December 2026

[Paper 5](../delay/article.pdf) · [Coverage](../COVERAGE.md) · [Series](README.md) · [Source digests](delay.sha256)

This paper has 71 compared declarations in 8 projects. Each declaration below links directly to its proof source. The independent statement files specify the complete hypotheses.

## Supported activation charges and singleton cliques

[05-charges](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges/verification/checker.log)

- [`Replication.GraphMargin.activation_supported`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges/TetraStereo/NoCharge.lean)
- [`Replication.GraphMargin.singleton_delay`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges/TetraStereo/NoCharge.lean)

## Five consecutive weights and a sharp delay of thirty-one

[05-cycle](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-cycle) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-cycle/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-cycle/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-cycle/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-cycle/verification/checker.log)

- [`Graviterra.Delay.consecutive_cycle`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-cycle/TetraStereo/Proof.lean)

## Weighted paths, optimal joint margins and integer delays

[05-delay](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/verification/checker.log)

Take a nonempty finite graph with symmetric nonnegative integer weights $q_{ij}$ and zero diagonal. Gains are at most one, with at most one positive row per probe. For distinct rows $i,j$, no multiset of at most $q_{ij}+1$ probes can give both rows positive totals. Write $P$ for the [minimum total weighted path count](../DELAY.md#the-question) over orders.

The best common margin is $1/P$. Reaching a common nonnegative integer target $t$ requires at least $tP$ letters. For a strict win, the general lower bound of $P$ in the margin theorem assumes that positive gains are constant within each row. The project also treats arbitrary positive gains up to one on weighted odd cycles and cliques with one heavier edge. The [separate equality paper](https://hexagonmath.org/2612.06621v1) settles the unrestricted minimum on general graphs.

- [`Graviterra.Delay.graph_margin`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Proof.lean)
- [`Replication.GraphMargin.odd_cycle_delay`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Replication/Bounds.lean)
- [`Replication.GraphMargin.heavy_edge_delay`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Replication/Bounds.lean)
- [`Replication.GraphMargin.order_iff_priced`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Replication/Bounds.lean)
- [`Replication.GraphMargin.order_iff_bounded`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Replication/Bounds.lean)
- [`Replication.GraphMargin.gap_dichotomy`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Replication/Bounds.lean)
- [`Replication.GraphMargin.DelayCover.unrestricted_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Replication/Bounds.lean)
- [`Graviterra.Delay.pentagon`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-delay/TetraStereo/Proof.lean)

## Weighted paths, sharp halfspace bounds and simultaneous order costs on forests

[05-forest](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/verification/checker.log)

Theorem 17 treats a finite weighted forest. Each position has gains at most one and at most one positive row. For distinct rows $i,j$, every subset of at most $q_{ij}+1$ positions gives at least one of the two a nonpositive total. The full word must beat each row’s nonnegative integer threshold $r_i$ strictly.

Let $N_i$ count the positive hits on row $i$. Let $M_i$ be the fewest of those hits whose gains exceed $r_i$ plus the losses on neighbors’ hits. In an order, set $x_i=1+r_i+\sum_{j\text{ before }i} q_{ij}x_j$. One finite distribution on orders satisfies $\mathbb E[x_i]\le M_i\le N_i$ simultaneously. For each nonnegative integer price vector $c$, some order of positive probability satisfies $\sum_i c_i x_i\le\sum_i c_i N_i$. The order may depend on $c$.

- [`Graviterra.Delay.no_split`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Obstruction.lean)
- [`Graviterra.Delay.threshold_prefix`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Threshold.lean)
- [`Graviterra.Delay.cut_clip`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Threshold.lean)
- [`Graviterra.Delay.leaf_increment`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Star.lean)
- [`Graviterra.Delay.star_win`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Star.lean)
- [`Graviterra.Delay.star_criterion`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Star.lean)
- [`Graviterra.Delay.residual_star`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Star.lean)
- [`Graviterra.Delay.response_box`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Credit.lean)
- [`Graviterra.Delay.fixed_credit`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Credit.lean)
- [`Graviterra.Delay.nested_order`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Credit.lean)
- [`Graviterra.Delay.exists_credit`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/CreditExists.lean)
- [`Graviterra.Delay.tree_product`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Coupling.lean)
- [`Graviterra.Delay.tree_law`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Coupling.lean)
- [`Graviterra.Delay.threshold_law`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/ThresholdLaw.lean)
- [`Graviterra.Delay.nested_costs`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Forest.lean)
- [`Graviterra.Delay.forest_budget`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/TreeBound.lean)
- [`Graviterra.Delay.forest_win`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/TreeBound.lean)
- [`Graviterra.Delay.two_stars`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Cuts.lean)
- [`Graviterra.Delay.cut_order`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Cuts.lean)
- [`Graviterra.Delay.cut_separator`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Cuts.lean)
- [`Graviterra.Delay.least_prefix`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Cuts.lean)
- [`Graviterra.Delay.forest_cut`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/ForestCut.lean)
- [`Graviterra.Delay.triangle_thirteen`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/DelayExamples.lean)
- [`Graviterra.Delay.common_threshold`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/DelayExamples.lean)
- [`Graviterra.Delay.halfspace_bound`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Halfspaces.lean)
- [`Graviterra.Delay.halfspace_sharp`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Halfspaces.lean)
- [`Graviterra.Delay.sun_gap`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/SunGap.lean)
- [`Graviterra.Delay.bipartite_threshold`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Bipartite.lean)
- [`Graviterra.Delay.bipartite_exact`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Cost.lean)
- [`Graviterra.Delay.Prefix.budget_exists`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Prefix.lean)
- [`Graviterra.Delay.Prefix.trim_hits`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Prefix.lean)
- [`Graviterra.Delay.Prefix.assertion_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Prefix.lean)
- [`Graviterra.Delay.Prefix.universal_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Prefix.lean)
- [`Graviterra.Delay.Prefix.assembled`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Joined.lean)
- [`Graviterra.Delay.Prefix.cut_law`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Blocks.lean)
- [`Graviterra.Delay.Prefix.Law.average`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/CutComplete.lean)
- [`Graviterra.Delay.Prefix.minimal_cuts`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/CutComplete.lean)
- [`Graviterra.Delay.Prefix.rounded_test`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Rounded.lean)
- [`Graviterra.Delay.Prefix.successful_cut_rounded`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Rounded.lean)
- [`Graviterra.Delay.Prefix.prune`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Prune.lean)
- [`Graviterra.Delay.Prefix.mixed_edge`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/CutExamples.lean)
- [`Graviterra.Delay.Prefix.rounded_path`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/CutExamples.lean)
- [`Graviterra.Delay.Prefix.cyclic`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/Cyclic.lean)
- [`Graviterra.Delay.Prefix.independent_rounding`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/RandomOrders.lean)
- [`Graviterra.Delay.Prefix.tops_exist`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/TopChain.lean)
- [`Graviterra.Delay.Prefix.prefix_search`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/PrefixSearch.lean)
- [`Graviterra.Delay.Prefix.full_prefix_passes`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-forest/TetraStereo/PrefixSearch.lean)

## Simultaneous neighbor-prefix bounds on arbitrary finite graphs

[05-simultaneous](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/verification/checker.log)

- [`Graviterra.Delay.Prefix.all_graphs`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/TetraStereo/Simultaneous.lean)
- [`Graviterra.Delay.Prefix.all_hits`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/TetraStereo/Simultaneous.lean)
- [`Graviterra.Delay.Prefix.simultaneous`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/TetraStereo/Simultaneous.lean)
- [`Graviterra.Delay.Prefix.arbitrary_word`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/TetraStereo/Simultaneous.lean)
- [`Graviterra.Delay.Prefix.priced_neighbors`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous/TetraStereo/Simultaneous.lean)

## Rounding a simultaneous integer split to a priced path order

[05-split](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-split) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-split/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-split/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-split/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-split/verification/checker.log)

- [`Replication.GraphMargin.split_order_weighted`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-split/TetraStereo/SplitOrder.lean)
- [`Replication.GraphMargin.split_order`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-split/TetraStereo/SplitOrder.lean)
- [`Replication.GraphMargin.split_budget`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-split/TetraStereo/SplitOrder.lean)

## Order bounds under finite multiplicities and the simultaneous prefix law from subset tests

[05-subsets](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/verification/checker.log)

- [`Replication.GraphMargin.limited_order_lower`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/TetraStereo/OnceRoom.lean)
- [`Replication.GraphMargin.limited_priced_lower`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/TetraStereo/OncePrice.lean)
- [`Graviterra.Delay.Prefix.general_win`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/TetraStereo/General.lean)
- [`Graviterra.Delay.Prefix.limited_expected`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets/TetraStereo/General.lean)

## The forest theorem for words with multiplicity

[05-words](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/verification/checker.log)

The [forest theorem for positions](#weighted-paths-sharp-halfspace-bounds-and-simultaneous-order-costs-on-forests) also has a formulation in the original probe alphabet. Here the pair exclusions apply to every short multiset, even one using more copies of a probe than the winning word contains. Each minimizing subword for $M_i$ must use available positive hits. Expanding copies into positions transfers the simultaneous expectation and price bounds. The [subset theorem](#order-bounds-under-finite-multiplicities-and-the-simultaneous-prefix-law-from-subset-tests) needs pair tests only on available copies.

- [`Graviterra.Delay.forest_word`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/TetraStereo/Repeat.lean)
