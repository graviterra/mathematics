# What the two counts see

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each appearance of a probe in a winning word becomes a separate position. Let $N_i$ count positions positive on row $i$. Since a position has at most one positive row, $\sum N_i$ is at most the length. Both counts below must fit the **same** $N_i$. This is the [joint necessary condition](TetraStereo/Replication/DelayJoint.lean).

## How many positions beat an assigned loss?

Let $F_i(S)$ be the least number of positive positions on row $i$ whose gains strictly exceed all its losses from positions positive on the other rows in $S$. The original word shows that this is defined. It is monotone, starts at one, and never exceeds $N_i$.

For $i\ne j$ take any $S$ missing $j$ and any $T$ missing $i$. Put $A=F_i(S)$ and $B=F_j(T)$. Write $K=F_i(S\cup\{j\})-A$ and $L=F_j(T\cup\{i\})-B$. The [prefix inequality](TetraStereo/Replication/DelayPrefix.lean) gives

$$
\left\lfloor\frac{K}{B}\right\rfloor+
\left\lfloor\frac{L}{A}\right\rfloor \ \ge\ q_{ij}.
$$

To see the reason for the two floors, take minimal sets of $A+K$ and $B+L$ positions for the enlarged losses. Their union beats the original losses on both rows. On each row separately, [rescale the gains and cap them at one](TetraStereo/Replication/DelayPrefixCap.lean) so the resulting scores on this union exceed $A-1$ and $B-1$. Rescaling is positive and clipping only decreases the scores, so short words still fail.

If the inequality fails, set $m=\lfloor K/B\rfloor+1$ and $r=\lfloor L/A\rfloor+1$. Then $m+r\le q_{ij}+1$. Choose a largest subset with at most $m,r$ positions of the respective types and both scores at most one. One score is nonpositive. If it is the first, at least $A$ first-row positions must remain outside. Otherwise their total could not exceed $A-1$. Thus the first quota $m$ was full, since one further such position would still respect both score caps. Delete this subset. The first score still exceeds $A-1$, the second exceeds $B-2$, and the remaining counts satisfy the same strict bounds with $B$ replaced by $B-1$. The case $B=1$ would leave fewer than $A$ first-row positions and is impossible. The symmetric case reduces $A$. This [strict descent](TetraStereo/Replication/DelayRace.lean) proves the inequality.

For the edge bound, take each row's minimum increment on adding each neighbor. Opposite minimum increments sum to at least the edge weight. Adding one neighbor at a time gives at least one plus the sum of those minima on each row. If every bound is tight, all increments must be independent of the other neighbors. The two floors then forbid a positive increment from passing through a vertex to a different neighbor. The resulting support admits a [two-coloring](TetraStereo/Replication/DelayRigidity.lean). A [two-level order](TetraStereo/Replication/DelayBasic.lean) realizes equality on any such graph.

These inequalities have a precise limitation. On a triangle with all weights two, $F_i(S)=2^{|S\setminus\{i\}|}$ satisfies every one of them. Its total is 12. [Every actual win costs at least 13](TetraStereo/Replication/DelayPrefixGap.lean).

## Simultaneous activation

The starting point is the activation method of *The exact delay forced by pairwise prohibitions*, §2. On a pair, a nonpositive score means the positions on the other side can pay for another gain. [One step](TetraStereo/Replication/DelayTriangleStep.lean) allocates $q_{ij}$ charges. [Row accounting](TetraStereo/Replication/DelayTriangleRow.lean) prevents a position from spending its loss on the same row twice. At a state with maximal total charges, [the edge inequalities](TetraStereo/Replication/DelayTriangleActive.lean) hold simultaneously.

Write $d_{ij}$ for charges at $i$ from $j$, and $X_i=1+\sum_j d_{ij}\le N_i$. On each positive edge at least one direction, say $i\to j$, satisfies

$$
X_i\le d_{ij}+d_{ji}, \qquad q_{ij}X_i\le(q_{ij}+1)d_{ij}+d_{ji}.
$$

Along $k\to i\to j$ with different endpoints the forward charges strictly increase, since $d_{ji}\ge X_i-d_{ij}\ge1+d_{ik}$. For a triangle select a sink. If the opposite edge has weight $x$, its charges sum to at least $x$. The two edges into the sink pay their weights $y,z$ plus at least $\min(y,z)$ times the opposite charges. Optimizing the middle vertex in the attaining order gives [the exact formula](TetraStereo/Replication/DelayTriangle.lean). The [counting lemma](TetraStereo/Replication/DelayTriangleCount.lean) covers absent edges too.

## Where 42 fails

On the 3-sun the centers are vertices $2,3,4$. The remaining vertices $0,1,5$ are joined respectively to the center pairs $(2,3),(2,4),(3,4)$. All edges have weight two. The [static transfer table](TetraStereo/Replication/DelaySunGraph.lean) gives counts $(11,3,1,4,21,2)$, totaling 42. The [cheapest order](TetraStereo/Replication/DelaySun.lean) is witnessed by $0,4,1,3,2,5$. Its word in vertex order is $(1,3,21,5,1,13)$, totaling 44.

To exclude every win of length at most 43, [name the centers](TetraStereo/Replication/DelaySunNames.lean) $a\to b\to c$ with $a\to c$. Name the remaining vertices $u,v,w$ on pairs $ab,ac,bc$. Each can occur before, between or after its two neighbors. This leaves 27 cases.

For each directed edge $i\to j$ assign vertex prices $A,B$ respectively. If $A\ge B$, a [linear combination](TetraStereo/Replication/DelayPrices.lean) of the two edge bounds gives

$$
A d_{ij}+B d_{ji}\ \ge\
\min\left(2B,\left\lfloor (A+B)/2\right\rfloor\right)X_i.
$$

Use rate zero if $A<B$. If each price is at most its vertex cost plus the rates on outgoing edges, summing cancels the transfers and bounds the total cost of the $X_i$ below by the sum of prices. With unit costs the [price table](TetraStereo/Replication/DelayCut.lean) proves 44 in 26 cases.

Only $u$ after both, $v$ between its neighbors and $w$ before both remains. Increasing selected costs from one to three gives the following additional bounds under the assumption $\sum X_i\le43$.

| Increased cost | Certified weighted sum at least | Consequence |
|---|---:|---|
| $b$ | 50 | $X_b\ge4$ |
| $u$ | 64 | $X_u\ge11$ |
| $w$ | 46 | $X_w\ge2$ |
| $c,v$ | 90 | $X_c+X_v\ge24$ |

Thus $N_a+N_b+N_u+N_w\le19$. The prefix inequality on $a,b$ gives $F_a(\{b\})+F_b(\{a\})\ge4$, forcing $F_b(\{a\})\ge N_w$. Adding $w$ at $b$ therefore costs at least two more positions because the other floor vanishes. Now $N_a+N_b\ge6$ and $N_u+N_w\ge13$. All slack is gone. The two rows $a,b$ have no room for any further increment. Applying the prefix inequality from each into $u$ forces $N_u\ge1+2(N_a+N_b)\ge13$, contradicting $N_u=11$.

The [four-row contradiction](TetraStereo/Replication/DelaySunRows.lean) and [joint bound](TetraStereo/Replication/DelaySunCost.lean) give [unrestricted delay 44](TetraStereo/Replication/DelayExact.lean). The two families of inequalities suffice here. Their sufficiency on general graphs is unknown.
