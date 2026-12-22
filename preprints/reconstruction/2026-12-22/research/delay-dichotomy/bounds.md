# Two bounds from the same word

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Expand a winning word into distinguishable [positions](TetraStereo/Replication/DelayPositions.lean). Put $N_i$ equal to the number of positions positive on row $i$. The earlier [activation theorem](TetraStereo/Replication/DelayTriangleActive.lean) supplies integer charges $d_{ij}≥0$ with
$$
X_i=1+\sum_j d_{ij}≤N_i.
$$
Every positive edge has a direction $i\to j$ for which
$$
X_i≤d_{ij}+d_{ji},\qquad q_{ij}X_i≤(q_{ij}+1)d_{ij}+d_{ji}.
$$

Choose one such direction on each edge. Give each vertex the rank $\sum_{k\to i}d_{ik}$. On $i\to j$ the charge $d_{ji}$ is at least $X_i-d_{ij}$, strictly greater than the rank of $i$. Since it contributes to the rank of $j$, ranks strictly increase along arrows. [Direction and rank](TetraStereo/Replication/SplitFlow.lean)

## The price of a monochromatic edge

For each ordered pair let $U_{ij}=\sum_{i\to k,\ k\ne j}q_{ik}$. On $i\to j$ the second inequality gives
$$
d_{ij}+d_{ji}≥q_{ij}+q_{ij}\sum_{k\ne j}d_{ik}.
$$
Sum and change the order of summation. In addition to $B=|V|+\sum_e q_e$, the word must pay at least $\sum_{i,j}d_{ij}U_{ij}$. This last sum is over ordered pairs. Write $Z_{ij}=d_{ij}U_{ij}+d_{ji}U_{ji}$ for the corresponding unordered budget.

Choose any subgraph $H$ of the positive support, keeping the original weights for the calculations. Give each edge $ij$ of $H$ a symmetric nonnegative price $p_{ij}$. It must satisfy $p_{ij}≤q_{ij}q_{ik}$ for every other edge $ik$ in $H$ and the same condition through $j$. Prices vanish off $H$.

Process the vertices in decreasing rank. Color a vertex true if it has a false successor in $H$, and false otherwise. On a monochromatic arrow both ends must be true. Each therefore has an outgoing edge in $H$ distinct from the given edge. [Coloring proof](TetraStereo/Replication/SplitColor.lean)

It follows that $q_{ij}U_{ij}$ and $q_{ij}U_{ji}$ both dominate $p_{ij}$. Since $d_{ij}+d_{ji}≥q_{ij}$, the unordered budget $Z_{ij}$ pays at least $p_{ij}$. Taking the cheapest possible coloring gives
$$
M≥B+\min_b\sum_{ij\in E(H),\,b_i=b_j}p_{ij}.
$$

The same $Z$ works for all subgraphs. Consequently the minima for different subgraphs may be **added** whenever no edge receives positive prices twice. The subgraphs can share vertices and use different colorings. [Edgewise proof](TetraStereo/Replication/SplitCut.lean) · [Packing theorem](TetraStereo/Replication/SplitBound.lean)

In particular a nonbipartite $H$ forces at least one monochromatic edge. Use the minimum incident-edge product in $H$ as a common price. For an odd cycle, [cutting at any vertex](TetraStereo/Replication/SplitCycle.lean) and [placing it between color classes](TetraStereo/Replication/SplitBend.lean) allows this bound to be attained at the minimum.

## A comparison graph

Reverse the ranks so that $f(j)<f(i)$ on $i\to j$. Let $H$ now be any symmetric integer graph with weights $0≤t_{ij}≤q_{ij}$, and let $p_i$ be its path counts in this reverse ranking. Suppose on every arrow with $t_{ij}>0$ that $p_i≥(t_{ij}+1)p_j$.

With $a=d_{ij}$, $b=d_{ji}$, $q=q_{ij}$ and $t=t_{ij}$, the activation constraints imply $q(X_i-a)≤a+b$ and $X_i-a≥1$. Thus
$$
p_i a+p_j b≥t p_j X_i+(q-t).
$$
For $t>0$, multiply $t(X_i-a)+(q-t)≤a+b$ by $p_j$ and use the growth condition. For $t=0$ the inequality follows from $a+b≥q$ and positivity of both prices.

Summing over edges cancels the terms containing $X_i$ because $p_i=1+\sum_{i\to j}t_{ij}p_j$. The word therefore costs at least
$$
\sum_i p_i+\sum_e(q_e-t_e).
$$
The ranking comes from the word. It separates neighbors and can tie nonneighbors. This lower bound holds simultaneously for every comparison graph satisfying the growth condition for that ranking. [Potential argument](TetraStereo/Replication/SplitPotential.lean) · [delay_potential](TetraStereo/Replication/SplitDense.lean)

If every edge of a complete graph has weight at least $q≥1$, keep $q$ throughout. The ranking is injective. Each path count is at least $q+1$ times every preceding count, and their sum is [the geometric sum](TetraStereo/Replication/SplitUniform.lean). The excess over $q$ is charged once on every edge. For a single heavier pair [putting it at the ends](TetraStereo/Replication/SplitEnds.lean) realizes this value.

## The remaining obstruction

There is a stronger sufficient certificate for any graph. If integers $d_{ij}≥0$ fit the row budgets $1+\sum_jd_{ij}≤N_i$ and satisfy simultaneously
$$
q_{ij}≤
\left\lfloor\frac{d_{ij}}{1+\sum_{k\ne i}d_{jk}}\right\rfloor+
\left\lfloor\frac{d_{ji}}{1+\sum_{k\ne j}d_{ik}}\right\rfloor
$$
on all edges, [split_order_weighted](TetraStereo/Replication/SplitOrder.lean) finds an order within the hit budget for any fixed nonnegative integer prices. It eliminates two-way interactions by comparing the two weighted costs after directing the entire edge each way. The denominators exclude the return edge. This makes the supporting charges strictly decrease along predecessor chains, so the recomputation terminates.

A separate [greedy loss bound](TetraStereo/Replication/SplitGreedy.lean) restricts the hit counts. For a set $S$ of neighbors of $i$, put $Q=\sum_{j\in S}q_{ij}$. If every $j\in S$ has $N_j≤q_{ij}$ and $q_{ij}N_j≤Q$, then [the center must have at least $1+Q$ hits](TetraStereo/Replication/SplitGreedyRows.lean). This argument uses disjoint short tests without equalizing the positive gains.

The simultaneous floor inequalities are an additional hypothesis. No extraction theorem from unrestricted words has been proved here.

[Overview](README.md) · [Amplification](amplification.md)
