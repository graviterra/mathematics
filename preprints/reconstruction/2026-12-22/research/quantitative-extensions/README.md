# Quantitative convex geometry under independent composition

**Graviterra · Exact margins, first wins and reconstruction**

A probe reports scores for several alternatives. In a word the scores add while each alternative stays fixed. A proposed label escapes the closure of its rivals as soon as some word gives it a strictly higher score than each rival. We study the length of the first such word, the score advantage and the measurements needed to reconstruct all alternatives.

## Three results

**[The graph margin and the first joint win](graph.md)** solves the continuous graph problem from *Quantitative frontiers*. When a short word may not beat both ends of an edge, give the edge weight equal to that length limit minus one. In each vertex order count increasing paths, multiplying weights along each path and counting a singleton as one. Let $P$ be the smallest total over orders. With positive gains capped at one and at most one positive gain per probe, the largest achievable continuous margin is **exactly $1/P$**. Each legal experiment admits one mixture of rivals that bounds every probe by this value. When the positive gains are constant within each row, the shortest possible joint win is **exactly $P$**. The same experiment attains both. The unrestricted first-win question for varying positive gains within a row remains open here.

**[Two priced probes](shapes.md)** determines exactly which pairs of allowances guarantee one common blocking mixture when each affordable word is blocked separately. Only two inequalities are needed, even with unbounded losses. At prices 3 and 5 with budget 15, the sharp cost-normalized allowance is $1/17$, although a word of cost 16 already exceeds the budget.

**[Three coordinates and three copies](probes.md)** gives exact panel sizes for finite nonempty families of unknown size in the unit cube. Every profile must lead all others by at least $g$ at some real frequency. With at most three copies per reading and $t$ known deletions, the minimum is $9(t+1)$ for $1/2<g<1$ and $10(t+1)$ at $g=1/2$. Below half, recovery fails in general. One exceptional family explains the extra reading at equality.

## Relation to previous work

The starting point was the previous 23-module *Quantitative convexity* package. The subsequent *Quantitative frontiers* archive gave written extensions for panel costs, movable labels, delays and graph margins. It also added nine Lean modules on pruning and grids. Its graph argument bounded the continuous optimum and identified cases of equality. The present proofs establish the general continuous formula, the discrete formula under the stated gain condition, the two-probe allowance region and the three-coordinate classification.

The [verification record](verification.md) distinguishes 24 new Lean modules from six reused dependencies. The archive includes the proof sources, the three groups of logs, the pins and the replay driver. Claims concern the finite score model. No external peer review or determination of publication priority is implied.
