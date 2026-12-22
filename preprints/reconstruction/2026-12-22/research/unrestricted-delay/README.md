# Unrestricted integer delay

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Does a change in the positive gains within a row ever shorten the first joint win?** The general question remains open. We prove equality with the order minimum for several families and give an exact criterion for a counterexample on any fixed graph. A six-vertex example shows why the old counting method alone cannot settle the question. Its static inequalities admit 42 positions. Its true delay is **44**.

## The experiment

A finite set of rivals indexes the rows of a real score table. A probe gives a gain of at most one against each rival, with no lower bound. It is positive on at most one row. In a word we add the same row's scores across probes, with repetitions allowed. A joint win has strictly positive total on every row. For distinct rivals $i,j$, the symmetric nonnegative integer $q_{ij}$ requires every word of length at most $q_{ij}+1$ to fail on at least one of those two rows. Set $q_{ii}=0$. Zero weight imposes only the single-probe restriction. See [Legal](TetraStereo/Replication/GraphTables.lean).

Let $M$ be the minimum length of a joint win over all finite legal tables. For an injective ranking $f$ set

$$
a_i(f)=1+\sum_{f(j)<f(i)} q_{ij}a_j(f),
\qquad P=\min_f \sum_i a_i(f).
$$

The [ordered table](TetraStereo/Replication/GraphOptimum.lean) achieves $M\le P$. Probe $j$ gains one on $j$, loses $q_{ij}$ on later $i$, and gives zero on earlier rows. Use $a_j(f)$ copies. The earlier graph results proved equality when all positive entries on a given row coincide. The earlier *Quantitative frontiers* history argument also proved unrestricted cases with a common edge weight. Its activation construction is formalized here with heterogeneous weights.

## What we can now prove

| Scope | Unrestricted minimum or criterion | Lean |
|---|---|---|
| Any graph | $M\ge B=\lvert I\rvert+\sum_{\{i,j\}}q_{ij}$ | [delay_edge_bound](TetraStereo/Replication/DelayBasic.lean) |
| Bipartite positive support | $M=P=B$ | [bipartite_delay](TetraStereo/Replication/DelayBasic.lean) |
| Nonbipartite positive support | $M>B$. If some order costs $B+1$, then $M=P=B+1$. | [delay_base_rigidity and delay_one_extra](TetraStereo/Replication/DelayRigidity.lean) |
| Any three vertices, weights $x,y,z$ | $M=P=3+x+y+z+\min(xy,yz,zx)$ | [triangle_delay](TetraStereo/Replication/DelayTriangle.lean) |
| 3-sun, weight two on all nine edges | $M=P=44$ | [unrestricted](TetraStereo/Replication/DelayExact.lean) |
| Any graph, $P\ge2$ | $M=P$ exactly when every admissible marking of short words on $P-1$ positions has a row with an equal-multiplicity cover. | [unrestricted_iff](TetraStereo/Replication/DelayTrade.lean) |

In the definition of $B$ each unordered pair occurs once. The Lean statements double the sums to stay in the natural numbers. All these results allow unequal positive gains within a single row.

## How to look for a counterexample

Put $n=P-1>0$ and make $n$ distinguishable positions. The following test has no score variables.

1. List every nonempty word on the positions whose length is at most $q_{ij}+1$ for some distinct $i,j$. A word is a multiplicity vector in $\mathbb N^n$. Include words using the same position several times.
2. For every word and every pair whose limit includes that word, mark at least one endpoint as losing it. Let $D_i$ contain all words marked at $i$. A word may be marked on several rows.
3. A row is balanced if some collection of at most $n$ distinct words from $D_i$, repeated with nonnegative integer multiplicities, uses each position exactly $m$ times for the same $m>0$.

**A counterexample exists on this graph exactly when some marking has no balanced row.** Equivalently, for each row rescale every listed multiplicity vector to have sum $n$. Test whether the all-ones vector belongs to their convex hull. This formulation involves finitely many finite convex-hull tests. The integer version bounds the number of distinct words. It supplies no explicit limit on their multiplicities.

Why only one length? Expand a winning word into [distinct positions](TetraStereo/Replication/DelayPositions.lean), then [pad with zero columns](TetraStereo/Replication/DelayPad.lean) to $n$. Each row loses every word marked on it. If a balanced row existed, adding up its losses would give a nonpositive score on $m$ copies of the winning word.

Conversely, suppose a marking avoids balance on every row. [Separate](TetraStereo/Replication/DelayBalance.lean) each normalized convex hull from the all-ones vector. Subtracting a constant from every coordinate of the separating functional sets the threshold to zero because all vectors have the same sum. Divide by a positive constant to cap gains at one. Each row now beats the all-ones vector and loses all its marked words. The pair rules hold by construction. The single-position words ensure at most one positive entry per column. This proves the [exact convex-hull criterion](TetraStereo/Replication/DelayCover.lean).

To obtain integer witnesses, absorb normalization into the nonnegative mixture coefficients. The [support reduction](TetraStereo/Replication/GraphSupport.lean) preserves all $n$ coordinates with at most $n$ columns. A [rational linear functional](TetraStereo/Replication/DelayRational.lean) sending one to one maps a real solution of these integer equations to a rational solution. If a coefficient becomes negative, move from the original solution toward that one until a coefficient first vanishes, then induct on the smaller support. [Clear denominators](TetraStereo/Replication/DelayIntegral.lean) to obtain equal positive integer totals.

The remaining universal problem is now combinatorial. Must every marking at the order minimum minus one have a balanced row? No exhaustive computation over graphs is claimed here.

See [the counting proof](counting.md) for the 3-sun and the two necessary conditions, and [the verification record](verification.md) for replay details.
