# The graph margin and the first joint win

**Graviterra · Quantitative convex geometry**

A proposed label has a gain $g_{ij}$ over rival $i$ on probe $j$. The same rival stays fixed while the probes in a word are added. A strict joint win is a word with positive total against every rival. It witnesses that the proposed label lies outside the rivals' closure. A real probability distribution on probes measures how far outside it can get.

## What changed

The later *Quantitative frontiers* archive, in *Delay, margin and mixture*, §3, gave
$$
M_h(G)\le 1/\Gamma_h(G)\le\min_D P_{h-1}(D).
$$
It obtained equality for comparability graphs, certain subdivisions, and every graph at $h=2$. Here we settle the **right-hand equality for every graph**. We also get the left-hand equality when the integer experiments have constant positive gain within each row. The latter pushes the older complete-graph argument in *Histories longer*, §3, to arbitrary graphs. The proofs allow a different length limit on each edge.

## The formula

Let $I$ be a nonempty finite set of rivals. Fix symmetric nonnegative integers $q_{ik}$ with $q_{ii}=0$. The experiment can use any finite number of probes, with real gains bounded above by one. Losses have no magnitude bound. A single probe beats at most one rival. For every distinct $i,k$, no word of length at most $q_{ik}+1$ may beat those two rivals together. Repeated probes are allowed. Setting $q_{ik}=0$ imposes only the single-probe restriction. A common limit $h$ corresponds to weight $h-1$ on the edges.

For each total order $f$, compute a number at each rival, in that order.
$$
a_i(f)=1+\sum_{f(k)<f(i)}q_{ik}a_k(f),
\qquad
P=\min_f\sum_i a_i(f).
$$
Equivalently count all increasing paths, including single vertices, with each path weighted by the product of its edge weights. The [path formalization](TetraStereo/Replication/GraphOrder.lean) counts actual paths with a choice of edge label at each step.

**Margin.** Over all legal score tables $g$ and all real probe distributions $p$, the attained maximum is
$$
\boxed{\displaystyle \max_{g,p}\min_i\sum_j g_{ij}p_j=1/P.}
$$
For each legal table there is a single probability distribution $\pi$ on the rivals with $\sum_i\pi_i g_{ij}\le 1/P$ simultaneously for all probes $j$. It may depend on the table.

**Delay.** Suppose that for each $i$ all strictly positive $g_{ij}$ equal the same $c_i>0$. The $c_i$ can differ and the losses remain arbitrary. Among these tables, the shortest possible joint win has length **exactly $P$**. Allowing unequal positive gains *inside* a row leaves the unrestricted shortest-word question open in general.

**One design attains both.** Choose a minimizing order and one probe per rival. Probe $k$ gives one against $k$, loses $q_{ik}$ against every later rival $i$ and gives zero against earlier rivals. If $k$ precedes $i$, beating $k$ requires at least one copy of $k$, and beating $i$ as well requires more than $q_{ik}$ copies of $i$. Thus the table is legal. The word $a(f)$ gives exactly one on every row. By induction along the order each integer joint win on this table uses at least $a_i(f)$ copies of every probe $i$. Normalizing that word gives margin $1/P$.

The Lean entry points are [graph_margin, graph_mixture and graph_delay](TetraStereo/Replication/GraphMargin.lean). The [Optimal record](TetraStereo/Replication/GraphOptimum.lean) spells out the order minimum, the attaining experiment and the universal bound. The imported normalization lemma is discharged by [normal](TetraStereo/Replication/GraphNormal.lean).

## Why arbitrary tables cannot do better

**Real frequencies.** Given margin $\delta>0$, divide the frequencies by $\delta$. Now the totals are at least one and the cost is $1/\delta$. [Compress the support](TetraStereo/Replication/GraphSupport.lean) while preserving every row total and never increasing the cost. A linear dependence lets us move in a cost-nonincreasing direction until a coefficient vanishes. Independent columns number at most $|I|$, and every rival needs a distinct positive column. There is exactly one per rival. Dividing each row by its positive entry only raises the required total achieved. We get nonnegative losses $L_{ij}$ off the diagonal with
$$
x_i\ge 1+\sum_j L_{ij}x_j.
$$
The [reduction](TetraStereo/Replication/GraphTables.lean) also keeps the pair prohibitions. [Separation](TetraStereo/Replication/GraphMixture.lean) converts the eventual distributional bound into the single rival mixture.

**Integer counts.** In the delay problem first divide each row by $c_i$. Count the positions $n_i$ beating $i$. For each ordered pair take the smallest loss on $i$ among probes beating $j$. The [two minima](TetraStereo/Replication/GraphUniform.lean) for opposite directions can be tested together, since each probe still delivers a full unit on its own rival. We get $\sum_i n_i$ at most the original length and
$$
n_i>\sum_j L_{ij}n_j.
$$
Here strict positivity can be **less than one**. Simply substituting this word into the margin theorem would lose the sharp bound.

## Eliminating two-way interactions

**Adjacent rays.** For a pair $i,j$ write $\ell=L_{ij}$ and $k=L_{ji}$. Winning both on their own probes means $m>\ell n$ and $n>km$, where $m,n$ count probes $i,j$. This open interval contains the ratio of the two feasible coordinates. It contains no short word. [Enlarge it](TetraStereo/Replication/GraphEdges.lean) to the adjacent rays at budget $q_{ij}+1$, using the [two-probe cells](shapes.md). This reduces losses and preserves all prohibitions. In the convention of the Lean files the rays count $j$ first, then $i$. We have
$$
\ell=b/a,\quad k=c/d,\quad ad-bc=1,\quad
a+b,\ c+d\le q_{ij}+1,\quad a+b+c+d\ge q_{ij}+2.
$$
One zero loss forces the other to equal $q_{ij}$. If both are positive, $\ell k=bc/(1+bc)\ge 1/2$. Since $x_j>k x_i$, more than half of $x_i$ goes to this one neighbor. The same holds at $j$. Thus [two-way edges form a matching](TetraStereo/Replication/GraphSeed.lean).

**The arithmetic step.** Use positive row requirements $u_i$ and keep a feasible vector $x$ with $x_i\ge u_i+\sum_j L_{ij}x_j$. In the margin problem set all requirements to one. In the integer problem start with exact residuals at the integer word. Rows with no two-way edge have an integer residual at least one. At a two-way edge $au_i\ge 1$ and $du_j\ge 1$, since every external loss is integral. These are the only lower bounds needed on the requirements. A [monotone fixed point](TetraStereo/Replication/GraphSupply.lean) gives equality in the row equations at no greater cost.

For a mixed pair put $X=x_i$, $Y=x_j$ and let $E,F$ be one plus the losses from all **external** neighbors at $i,j$ respectively. Then
$$
X-\ell Y=u_i+E-1,\qquad Y-kX=u_j+F-1.
$$
Set $p=b+d-1$, $r=c+a-1$. Both are positive and $p+r\ge q_{ij}$. The [determinant calculation](TetraStereo/Replication/GraphRation.lean) gives
$$
X=ad(u_i+E-1)+bd(u_j+F-1)\ge E+pF,\qquad
Y\ge F+rE .
$$
Indeed $ad u_i+bd u_j\ge d+b$, $ad\ge1$ and $bd\ge b+d-1$. Thus $(X,Y)$ dominates the average with weights $p,r$ of the forward and reverse solutions $(E+q_{ij}F,F)$ and $(E,F+q_{ij}E)$. Each solution uses unit requirements on the two endpoints.

**Why a local choice controls the whole graph.** [Choose a two-way edge](TetraStereo/Replication/GraphTurn.lean) whose smaller endpoint value is minimal among all two-way edges. Write $t=\min(X,Y)$. Every external input to either endpoint comes from a vertex of value strictly below $t$. Indeed its coefficient is an integer at least one and $E,F\le t$. All vertices below $t$ have only one-way interactions and depend only on still smaller vertices.

Consider both replacements simultaneously, with vectors $y,z$ starting at zero. Iterate the new row equations. Maintain the following bounds.

* Below $t$ both vectors stay bounded by $x$ separately.
* The source coordinate in the first replacement stays at most $F$ and the source in the second stays at most $E$.
* At every vertex $s$, $p y_s+r z_s\le(p+r)x_s$.

The first two statements follow from the external input bounds. At the replaced endpoints the third follows from the determinant calculation. Elsewhere it follows by linearity and nonnegativity. The [joint fixed point proof](TetraStereo/Replication/GraphSupply.lean) maximizes the sum of both vectors on the closed bounded set satisfying these bounds, nonnegativity and the condition that neither vector decreases at the next step. Applying the update preserves this set. At a maximum both vectors must therefore be fixed. One costs at most the original total.

The replacement removes a two-way edge and preserves the [requirements](TetraStereo/Replication/GraphSplit.lean) on all remaining ones. [Repeated elimination](TetraStereo/Replication/GraphNormal.lean) leaves only one-way interactions. Each goes from a strictly smaller to a larger coordinate, so [sorting](TetraStereo/Replication/GraphSort.lean) gives the claimed order. With unit requirements the equations now count exactly the increasing paths. Hence $P\le 1/\delta$ in the continuous case and $P\le\sum_i n_i$ in the discrete case.

A further [integrality theorem](TetraStereo/Replication/GraphBlocks.lean) proves that even before orienting the two-way edges, any real feasible vector with unit requirements bounds an exact integral fixed point from above. The graph proof uses the more general positive requirements to cover strict integer wins with fractional residuals.

## Remaining gap

When one row has different positive gains on different probes, choosing its cheapest interaction with each neighbor can change its own benefit. The counting step for integer words no longer follows. The real support compression preserves totals but can change integer counts to fractional ones. The general delay $M_h(G)$ in this larger class remains a separate question.
