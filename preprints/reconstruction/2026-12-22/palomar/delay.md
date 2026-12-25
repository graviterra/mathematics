# Graviterra · Weighted paths, joint margins and integer delay

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 25 December 2026

[Paper 5](../delay/article.pdf) · [Coverage](../COVERAGE.md) · [Series](README.md) · [Source digests](delay.sha256)

The paper and its formal supplements have 80 compared declarations in 8 projects. Each declaration below links directly to its proof source. The independent statement files specify the complete hypotheses.

<a name="supported-activation-charges-and-singleton-cliques"></a>

## Deterministic path orders for simultaneous hit capacities

**Seven supplementary results.** Take a finite graph with symmetric nonnegative integer weights $q_{ij}$ and zero diagonal. A real gain table has entries at most one and at most one positive row per probe. On each distinct pair $i,j$, no multiset of at most $q_{ij}+1$ probes may give both rows positive totals. Repetitions are unrestricted. A word wins when every row total is strictly positive. Its hit count $H_i$ counts copies of probes with positive gain at row $i$. A capacity vector $N$ is feasible if some such table and winning word have $H_i\le N_i$ for all $i$.

Give vertices distinct ranks $f$ and orient every positive edge from earlier to later. The weighted path counts satisfy $p_i(f)=1+\sum_{j:f(j)<f(i)}q_{ij}p_j(f)$. For weights zero or one, $N$ is feasible exactly when **one order** satisfies $p_i(f)\le N_i$ for every row. The coordinatewise minimal feasible vectors are exactly these path vectors. For arbitrary weights, two path vectors are comparable coordinatewise only when equal. They are equal if and only if the orders agree on every positive edge.

For larger weights let $a_i(f)$ count paths after replacing each positive weight by one. Every winning word admits one order and nonnegative integer charges $e_{ij}$, zero on nonedges, with

$$
a_i(f)+\sum_j e_{ij}\le H_i,\qquad
e_{ij}+e_{ji}=(q_{ij}-1)a_i(f)\quad\text{on each positive edge }i\to j.
$$

For every nonnegative integer price vector $c$, the same order satisfies

$$
\sum_i c_i a_i(f)+\sum_{i\to j}\min(c_i,c_j)(q_{ij}-1)a_i(f)\le\sum_i c_i H_i.
$$

These are necessary weighted bounds. On a single edge of weight $2t-1$ for $t\ge2$, capacities $(t,t+1)$ are feasible and minimize the total. Every order nevertheless requires weighted count $2t$ at the later vertex. Thus the unit-weight criterion cannot extend unchanged to weighted graphs.

The two original comparisons cover supported charges in Lemma 6 and the singleton case of Theorem 11.

[05-charges](https://github.com/graviterra/reconstruction-proofs/tree/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/verification/checker.log)

- [`Replication.GraphMargin.activation_order`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/HitOrder.lean)
- [`Replication.GraphMargin.support_all_prices`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/HitOrder.lean)
- [`Replication.GraphMargin.unit_hit_iff`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/HitOrder.lean)
- [`Replication.GraphMargin.paths_antichain`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/HitOrder.lean)
- [`Replication.GraphMargin.paths_orientation_iff`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/HitOrder.lean)
- [`Replication.GraphMargin.unit_minimal_hits`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/HitOrder.lean)
- [`Replication.GraphMargin.weighted_hit_gap`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/HitOrder.lean)
- [`Replication.GraphMargin.activation_supported`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/NoCharge.lean)
- [`Replication.GraphMargin.singleton_delay`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-charges/TetraStereo/NoCharge.lean)

<a name="five-consecutive-weights-and-a-sharp-delay-of-thirty-one"></a>

## Extremal weight placements and unbounded delay ratios on odd cycles

**Two supplementary results.** Delay is the shortest winning word over all finite legal gain tables, using the unrestricted multiset tests above. For $N=2n+3$ with $n\ge0$, give the cycle edges positive integer weights $a_0\le\cdots\le a_{N-1}$ in any cyclic order. Write $L=N+\sum_i a_i$. Corollary 9 gives $L$ plus the smallest product of adjacent weights for a fixed placement. Over all placements the exact extrema are

$$
d_{\min}=L+a_0a_1,\qquad
d_{\max}=L+\min_{0\le r\le n}a_r a_{N-2-r}.
$$

Sorted order attains the minimum. Alternating the largest and smallest remaining entries, starting with the largest, attains the maximum. On a pentagon, two copies of $m$ and three of $m^2$ give delays $5+2m+4m^2$ and $5+2m+3m^2+m^3$ respectively. Their ratio grows without bound as $m$ grows. The multiset stays fixed within each comparison.

The original comparison gives delay 31 for the weights $2,3,4,5,6$ in that order, with winning multiplicities $(1,3,14,1,12)$.

[05-cycle](https://github.com/graviterra/reconstruction-proofs/tree/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/verification/checker.log)

- [`Graviterra.Delay.odd_cycle_rearrangement`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/TetraStereo/Proof.lean)
- [`Graviterra.Delay.unbounded_pentagon_ratio`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/TetraStereo/Proof.lean)
- [`Graviterra.Delay.consecutive_cycle`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-cycle/TetraStereo/Proof.lean)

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

The [forest bound in §10, Theorem 17](../delay/source/article.tex#L950-L963) is the precursor. The four comparisons here concern [§11, Theorem 18](../delay/source/article.tex#L1073-L1094) of the [published paper](https://hexagonmath.org/2612.06670v1) and its first two proof steps, for **every finite graph**.

Take symmetric nonnegative integer weights $q_{ik}$ with zero diagonal. Real gains $g_{ij}$ are at most one, with at most one positive row per letter. For distinct rows $i,k$, test each integer subword $0\le v\le w$ of length at most $q_{ik}+1$, including when $q_{ik}=0$. At least one of the two totals $S_i(v)=\sum_j g_{ij}v_j$ and $S_k(v)$ must be nonpositive. Expanding each letter into its available copies turns these tests into subset tests.

For nonnegative integer thresholds $r_i$ and distinct ranks $f(i)$, set

$$
X_i(f,r)=1+r_i+\sum_{k:f(k)<f(i)}q_{ik}X_k(f,r),\qquad
H_i=\sum_{j:g_{ij}>0} w_j.
$$

* [Step 1](../delay/source/article.tex#L1097-L1121), `limited_order_lower`. If $S_i(w)>0$ for every row, some order satisfies $\sum_i X_i(f,0)\le\sum_j w_j$. The right side includes letters with no positive gains.
* [Step 2](../delay/source/article.tex#L1123-L1134), `limited_priced_lower`. If $S_i(w)>r_i$ for every row, then for every nonnegative integer price vector $c$ some order satisfies $\sum_i c_i X_i(f,r)\le\sum_i c_i H_i$. The order may depend on $c$.

For the simultaneous bound, let $M_i$ be the smallest number of positions positive on row $i$ whose total there strictly exceeds $r_i$ plus the losses on positions positive on its neighbors. Under the Step 2 hypotheses, one probability law satisfies $\mathbb E X_i(f,r)\le M_i\le H_i$ for every row. For expanded positions, `general_win` also supplies an order of positive probability for each price vector with cost at most $\sum_i c_i M_i$. For repeated letters, `limited_expected` gives the law and $1+r_i\le M_i\le H_i$.

[05-subsets](https://github.com/graviterra/reconstruction-proofs/tree/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/verification/checker.log)

- [`Replication.GraphMargin.limited_order_lower`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/TetraStereo/OnceRoom.lean)
- [`Replication.GraphMargin.limited_priced_lower`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/TetraStereo/OncePrice.lean)
- [`Graviterra.Delay.Prefix.general_win`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/TetraStereo/General.lean)
- [`Graviterra.Delay.Prefix.limited_expected`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/TetraStereo/General.lean)

## The forest theorem for words with multiplicity

This supporting project retains its one comparison in the index. The [subset theorem](#order-bounds-under-finite-multiplicities-and-the-simultaneous-prefix-law-from-subset-tests) covers the broader graph result.

[05-words](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/verification/checker.log)

The [forest theorem for positions](#weighted-paths-sharp-halfspace-bounds-and-simultaneous-order-costs-on-forests) also has a formulation in the original probe alphabet. Here the pair exclusions apply to every short multiset, even one using more copies of a probe than the winning word contains. Each minimizing subword for $M_i$ must use available positive hits. Expanding copies into positions transfers the simultaneous expectation and price bounds. The [subset theorem](#order-bounds-under-finite-multiplicities-and-the-simultaneous-prefix-law-from-subset-tests) needs pair tests only on available copies.

- [`Graviterra.Delay.forest_word`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/05-words/TetraStereo/Repeat.lean)
