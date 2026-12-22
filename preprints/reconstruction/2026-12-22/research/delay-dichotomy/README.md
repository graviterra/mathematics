# Unrestricted integer delay under unequal edge weights

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**The universal question remains open.** We prove equality with the order minimum on two infinite families and a dichotomy for the full problem. If even one graph admits a shorter word, increasing only the weights incident to a single new vertex produces unbounded additive gaps. The numbers of vertices and probe types stay fixed throughout this sequence.

## The experiment

A finite graph has symmetric integer weights $q_{ij}≥0$ with zero diagonal. A probe is a real column with every entry at most one and at most one positive entry. A word $w$ uses each probe $j$ a nonnegative integer number $w_j$ of times. It wins on row $i$ when $\sum_j g_{ij}w_j>0$. For each distinct pair $i,k$, every word of length at most $q_{ik}+1$ must fail on at least one row of the pair. The same probe may occur repeatedly in these tests. This is the original [Legal](TetraStereo/Replication/GraphTables.lean) definition.

Let $M$ be the shortest joint win over all finite legal tables. For an injective ranking $f$ define

$$
a_i(f)=1+\sum_{f(j)<f(i)} q_{ij}a_j(f),\qquad P=\min_f\sum_i a_i(f).
$$

The [ordered construction](TetraStereo/Replication/GraphOptimum.lean) proves $M≤P$. Probe $j$ scores one on $j$, loses $q_{ij}$ on later rows $i$, and is zero on earlier rows. Taking $a_j(f)$ copies leaves a net score of one on every row. The question is whether unrestricted positive gains within a row can reduce the integer length.

## Exact answers

Write $B=|V|+\sum_e q_e$, counting each unordered edge once.

| Positive support and weights | Unrestricted answer | Formal result |
|---|---|---|
| An odd cycle of any length at least three, with arbitrary positive integer weights | $M=P=B+\min_v q_{v-1,v}q_{v,v+1}$ | [odd_cycle_delay](TetraStereo/Replication/SplitExact.lean) |
| A complete graph on $m$ vertices, weight $q≥1$ throughout except for one edge of weight $q+z$, $z≥0$ | $M=P=\sum_{k=0}^{m-1}(q+1)^k+z$ | [heavy_edge_delay](TetraStereo/Replication/SplitHeavy.lean) |

Both statements produce a cheapest injective ranking, a legal attaining table, a unit net score on every row and a lower bound against arbitrary finite legal tables. The earlier uniform-weight history argument already covered odd cycles with constant weights and uniform complete graphs. Earlier unrestricted results also included weighted triangles and bipartite support. The extra content here concerns heterogeneous weights, including unbounded cycle lengths and unbounded clique sizes.

The first proof finds two incident edges of minimum product. Removing their common vertex leaves an alternating path. Put the removed vertex between the two color classes. The resulting order has exactly one two-edge path, and its weight is the extra term. A [more general criterion](TetraStereo/Replication/SplitOdd.lean) permits an arbitrary graph with such a degree-two vertex and a nonbipartite witness subgraph certifying its product.

In the second proof, an increasing path that uses the exceptional edge can use no other edge if its endpoints are first and last. The [lower bound](TetraStereo/Replication/SplitDense.lean) holds for **any** complete graph with weights at least $q$. Every edge pays its excess above $q$ in addition to the full geometric sum. Equality with multiple heavier edges is not asserted.

See [the counting proofs](bounds.md) for the weighted cut inequality, adding lower bounds on overlapping subgraphs, and the comparison with a cheaper graph.

## A test for the full problem

The following are [equivalent in Lean](TetraStereo/Replication/SplitDichotomy.lean) as statements over all finite index types.

1. Every winning word costs at least the cheapest order.
2. With the finite types of rivals and probes fixed, some finite additive error suffices uniformly over all weights, legal tables and words.
3. Every row can have its own nonnegative integer price and its own positive integer input demand in the strengthened inequality below.

For a word let $N_i=\sum_{j:g_{ij}>0}w_j$. Choose nonnegative integers $c_i,r_i$. Assume $\sum_j g_{ij}w_j>r_i$ on every row. The third assertion asks for an injective order $f$ with

$$
x_i=1+r_i+\sum_{f(j)<f(i)}q_{ij}x_j,
\qquad \sum_i c_i x_i≤\sum_i c_i N_i.
$$

This gives two directions for further work. To prove equality it suffices to establish any finite additive error for each pair of finite index types. To refute equality it suffices to violate the priced assertion, even if the original table passes the unweighted test. [The construction](amplification.md) converts such a violation to an ordinary one using two additional rivals and two additional probes.

The proofs also give a [sufficient simultaneous integer split](TetraStereo/Replication/SplitOrder.lean) and a [necessary bound on selected neighbors](TetraStereo/Replication/SplitGreedyRows.lean). Producing a simultaneous split from every legal win would prove the original lower bound. That implication is unresolved. No numerical candidate is used as evidence of a counterexample.

[Verification and reproduction](verification.md)
