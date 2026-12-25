# Integer delay under unequal gains

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 25 December 2026

[Series](README.md) · [Paper 5](delay/article.pdf) · [Formal targets](palomar/delay.md) · [Gap theorem](research/delay-dichotomy/amplification.md)

**The unrestricted equality $M=P$ is proved.** The separate paper [Integer delay](https://hexagonmath.org/2612.06621v1) and its [Lean proof](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3) settle the minimum length question. The [statement map](../../integer-delay/2026-12-23/#eight-formal-statements) links all [eight registered statements](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000173&version=1) to their proofs. Paper 5 gives a simultaneous bound for each particular winning word, even when pair exclusions are tested only on subsets of the positions in that word.

The [cut supplement](CUTS.md) gives a necessary condition on all cuts at once in a hypothetical smallest counterexample to a priced formulation. It also treats a cyclic instance that defeats the integer split certificate. See the [formal coverage](COVERAGE.md).

## The question

A probe scores at most one on each row, and positively on at most one row. Losses are unrestricted. A word may repeat probes. For each pair $i,j$ no word of at most $q_{ij}+1$ probes may have both totals positive. The weights are symmetric nonnegative integers and $q_{ii}=0$. Let $M$ be the smallest length of a joint strict win over all such tables. In any vertex order $f$ define

$$
x_i(f)=1+\sum_{f(j)<f(i)}q_{ij}x_j(f),\qquad P=\min_f\sum_i x_i(f).
$$

The ordered table realizes $P$. Its optimum real margin is $1/P$, which is also the best possible over all legal tables. A strictly positive integer-word score may be arbitrarily small, so the margin bound alone does not give $M\ge P$.

If every score must be **at least a nonnegative integer $t$**, the answer for all graphs is exactly $tP$. Normalize a word of positive length $n$ to obtain $t/n\le 1/P$. Repeat the ordered word $t$ times for equality, using the empty word at zero. The [formal result](research/graph-margin/TetraStereo/Replication/GraphExtrema.lean) and [pentagon with delay 28](research/graph-margin/TetraStereo/Replication/GraphPentagon.lean) are included in Section 11.

## What is proved

**Theorem 18 in Paper 5** applies to any finite graph. Suppose that gains are at most one, each position is positive on at most one row, and each total strictly exceeds its nonnegative integer threshold. Test each pair on subsets of the given positions of size at most $q_{ij}+1$. No position can be reused in a test. For each row sort its positive gains in descending order and take the shortest prefix exceeding its threshold plus losses from positions hitting neighbors. One distribution on orders bounds every expected count by the corresponding prefix length. It need not realize prescribed edge probabilities. See the [subset theorem](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/05-subsets/Challenge.lean).

The [four comparisons for Theorem 18](palomar/delay.md#order-bounds-under-finite-multiplicities-and-the-simultaneous-prefix-law-from-subset-tests) also state the deterministic bounds from Steps 1 and 2. With zero thresholds, some order has total path count at most the word length. For general nonnegative integer thresholds and each nonnegative integer price vector, some order has priced loaded count at most the priced hit count.

### Earlier steps in the argument

* The [formal margin theorem](research/quantitative-extensions/graph.md) also gives $M=P$ when positive gains within each row are constant. Prior unrestricted cases include bipartite support, weighted triangles, a [six-vertex example](research/unrestricted-delay/counting.md) with $P=44$, [arbitrarily weighted odd cycles and complete graphs with one heavier edge](research/delay-dichotomy/README.md).
* The [dichotomy](research/delay-dichotomy/amplification.md) shows that even one strict counterexample forces unbounded additive gaps under a one-vertex enlargement with varying weights. It also makes the universal assertion equivalent to the version with prices and demands.
* **Theorem 17 in Paper 5** proves the stronger version on forests. Give row $i$ a nonnegative integer threshold $r_i$, replace the initial one by $1+r_i$ and let $N_i$ count the positions positive on that row. Every legal word beating all thresholds admits a single distribution on orders with $\mathbb E x_i(f)\le N_i$ simultaneously for all $i$. Thus for each nonnegative price vector there is an order costing at most the word’s hit cost. The order may depend on the prices. The ordinary forest equality was known from the bipartite result. Theorem 18 extends this simultaneous conclusion beyond forests.
* **Theorem 15** gives an exact test on a star. Put $b_i=1+r_i$ and $c_i=(N_i-b_i)/q_i$ for each leaf of the center $C$. For budgets $N\ge b$ an order distribution as above exists exactly when
$$
\int_0^{N_C} \frac{du}{b_C+\sum_{i:\,c_i<u}q_i b_i}\ge1.
$$

## Why a single split fails

In Proposition 14 the two edge weights are four and one. The third pair has weight zero. A high center probe, a low center probe and one probe for each leaf give

| Row | High | Low | First leaf | Second leaf | Total |
|---|---:|---:|---:|---:|---:|
| Center | 1 | 1/16 | −1/4 | −1/16 | 1/16 |
| First leaf | −3 | 0 | 1 | 0 | 1 |
| Second leaf | −1 | 0 | 0 | 1 | 1 |
| Multiplicity | 1 | 3 | 4 | 2 | 10 probes |

The first pair cannot win within five positions. With the high probe it needs four first-leaf probes, which cancel the high gain. Without it even four low probes cannot overcome one first-leaf probe. The second pair cannot win within two positions. The hit budgets are $(4,4,2)$. Writing $u,v$ for the proposed center charges, the split inequalities would require

$$
  4\le u+\lfloor 3/(1+v)\rfloor,\qquad
  1\le v+\lfloor 1/(1+u)\rfloor,\qquad
  1+u+v\le4.
$$

The first two imply $u,v\ge1$ and then $u\ge3$, a contradiction. Yet placing the center first with probability $3/4$ and last with probability $1/4$ averages the order vectors $(1,5,2)$ and $(6,1,1)$ to $(9/4,4,7/4)$, within budget. This separates the useful convex conclusion from the stronger integer certificate.

## What breaks on cycles

The forest proof uses a local fixed point and a joint sampling law. A tree lets us sample incident orientations independently on opposite sides of an edge once its direction is fixed. On a cycle those two sides can remain connected. Here is a precise check on one possible extension, supplementing Section 10.

In the fixed point proof one can tighten the response boxes to
$q_{ij}p'_{ij}\le\lfloor D^\sigma_{ji}/A^\sigma_{ij}\rfloor$.
The prefix inequality still guarantees nonemptiness, and the same closed-graph argument applies. Set $a_{ij}=F_i(H_{ij})$ with $H_{ij}=\{k:p_{ki}>p_{ji}\}$. Whenever $p_{ki}>0$, some contributing refinement gives $D^\sigma_{ik}\ge A^\sigma_{ki}\ge a_{ki}$. In a nested local realization, $k\to i\to j$ requires $p_{ki}>p_{ji}$, up to null events. The whole incoming tie group containing $k$ belongs to $H_{ij}$. Telescoping in that refinement yields $a_{ij}\ge1+a_{ki}$. Hence every such joint realization is acyclic.

On a bipartite graph one common uniform variable $U$ realizes the nested laws by taking a left-to-right arrow exactly when $U<p_{ij}$ for its left endpoint $i$. This resolves acyclicity. It leaves a correlation problem. A three-edge path directed successively right, left and right with three marginal probabilities $3/4$ occurs for $1/4<U<3/4$, with probability $1/2$ exceeding $(3/4)^3$. This example concerns the sampling rule alone. It supplies no counterexample to the graph inequality. On an odd cycle, nested incident events need not even admit joint sampling, as seen when all probabilities are one half.

The [Lean target index](palomar/delay.md) links the split obstruction, star criterion, forest result, cycle examples and general subset theorem to their comparison statements.
