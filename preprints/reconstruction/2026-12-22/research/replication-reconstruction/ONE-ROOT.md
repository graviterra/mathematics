# Convex geometries with just one possible dependent point

**Graviterra** · Independent composition

[Probe counts](PROBES.md) · [Transpose duality](DUALITY.md) · [Long plateaus](PLATEAU.md) · [Three or more probes](DEEP-HIGHER-SCORES.md)

Let $V$ consist of $n\ge1$ leaves and let $z$ be one more label. Let $\Delta$ be any simplicial complex containing every singleton of $V$. Set
$$
 C_\Delta(A)=
 \begin{cases}
 A & A\cap V\in\Delta,\\
 A\cup\{z\} & A\cap V\notin\Delta .
 \end{cases}
$$
This is a closure by downward heredity of the faces, and anti-exchange holds since at most one missing point can enter. Every singleton is closed. The nontrivial implications are completely determined by the minimal nonfaces of $\Delta$. This is the simplest class where arbitrary premises can interact.

We use $p_N$ for the least number of additive probes giving this closure both through cost $N$ and at all later costs, as defined in [Probe counts](PROBES.md#1-two-resources).

## 1. A realization lemma

For $d\ge2$, the following are equivalent.

1. $p_\infty(C_\Delta)\le d$.
2. $\Delta$ is the nerve of strict affine halfspaces restricted to a $(d-1)$-simplex. In barycentric coordinates there are $v_a\in\mathbb R^d$ such that
$$
 I\in\Delta
 \quad\Longleftrightarrow\quad
 \exists w\ge0,\quad \sum_j w_j=1,\quad w\cdot v_a<0\quad(a\in I).
 \tag{1}
$$

Necessity holds with $v_a=f(a)-f(z)$, using rational approximation for strict inequalities. The converse requires ensuring that **all** the leaves are indispensable. It is not enough to reproduce the comparisons at $z$.

**Proof of sufficiency.** Set the root profile to zero. Choose an interior witness $w_F$ for each maximal face $F$, possible by a small perturbation. Each vertex $a$ missing from some maximal face has a positive coordinate in $v_a$. Indeed $w_F\cdot v_a\ge0$ when $a\notin F$, while $v_a\ne0$ by singleton feasibility. If $a$ belongs to every maximal face, replace its vector by $e_1-c\mathbf1$ where $\max_F(w_F)_1<c<1$. Its new coordinate is positive somewhere, and all selected witnesses still work. No new face is created since a vertex belonging to every maximal face can be adjoined to any face.

Now perturb all coordinates slightly **upward**, keeping every chosen strict witness. This cannot create a new face. Avoid positive proportionality among the finitely many vectors, possible since $d\ge2$.

For each leaf choose $d$ linearly independent positive directions where its vector has strictly positive evaluation. Take $W$ to be the union of all these choices. With $t_+=\max(t,0)$ set
$$
 P(v)^2=\sum_{w\in W}(w\cdot v)_+^2,\quad
 u_a=\frac{v_a}{P(v_a)},\quad
 q_a=\sum_{w\in W}(w\cdot u_a)_+ w .
$$
Positive rescaling preserves (1). We have $q_a\cdot u_a=1$ and, by Cauchy–Schwarz,
$$
 q_a\cdot u_b
 \le\sum_{w\in W}(w\cdot u_a)_+(w\cdot u_b)_+
 \le 1 .
$$
Equality would make the two vectors of positive parts identical. Looking at the $d$ independent rows selected for $a$ forces $u_a=u_b$, which excludes distinct leaves. Thus each $q_a$ strictly exposes its leaf against both the root and all other leaves. Approximate rationally and clear denominators to obtain actual words. ∎

This result concerns unlimited copies. New directions introduced to expose the leaves can be expensive. The next case admits an exact answer even with a cutoff.

## 2. Two probes have an exact combinatorial and arithmetic criterion

Let $G$ be the graph whose edges are the generating pairs, i.e. the two-element nonfaces. A **chain graph** is a bipartite graph whose neighborhoods on one side are nested by inclusion. Equivalently the neighborhoods on both sides are nested. Isolated vertices are allowed.

At a single specified root, the planar criterion is due to [Hachimori, Theorem 2.3](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=9). A bipartite graph with no induced pair of disjoint edges is a chain graph. The additional questions here are exposing all other leaves on the same scores and the exact finite word budget. See the [prior work comparison](PRIORITY.md).

**Theorem.** A one-root geometry as above has $p_\infty=2$ exactly when every minimal nonface has size two and $G$ is a chain graph. Include the edgeless case if there are no nonfaces. For these geometries,
$$
 p_N=2\quad\Longleftrightarrow\quad
 1+\sum_{j=1}^N\varphi(j)\ \ge\
 \begin{cases}
 n & G\text{ has an edge},\\
 n+1 & G\text{ is edgeless}.
 \end{cases} \tag{2}
$$
Thus whenever two probes suffice in this class, meeting the counting bound for strict winners also suffices. This contrasts with the [general two-probe problem](DEEP-TWO-SCORES.md) where optimal cutoffs can grow doubly exponentially.

**Necessity.** One probe cannot realize the incomparable singleton closures. With two, write $t$ for the frequency of the second probe. The region where the root beats a leaf is an interval in $[0,1]$ defined by a strict affine inequality. Pairwise intersecting finite families of intervals have nonempty intersection, so the only minimal obstructions are pairs. Every leaf must also beat the root somewhere, hence its interval is a left or a right segment with a breakpoint strictly inside $(0,1)$. Same-side intervals always meet and cross-side disjointness is determined by comparing the two breakpoints. This gives a chain graph. Each leaf needs its own winning direction, and if the graph is empty so does the root. The left side in (2) counts exactly the directions of cost at most $N$.

**Sufficiency.** For no edges use the identity-closure construction in [Probe counts](PROBES.md#4-what-happens-at-one-copy). Otherwise group the nonisolated vertices into nonempty classes $A_1,\ldots,A_k$ on one side and $B_1,\ldots,B_k$ on the other such that
$$
 A_i\text{ is completely joined to } B_j\quad\Longleftrightarrow\quad i\le j .
$$
Indeed group equal neighborhoods on the first side in decreasing order, and take the successive differences on the second. Put all isolated vertices in $B_0$.

Choose $n$ available distinct frequencies, including 0 and 1, and assign them increasingly, one per leaf, in the order
$$
 B_0,\ B_1,\ldots,B_k,\ A_1,\ldots,A_k .
$$
Write $t_b$ for the frequency assigned to leaf $b$. We construct an affine score for each leaf as a function of $t$, with the root at zero. Its values at 0 and 1 are the two primitive scores.

Give each $B$ leaf a line of the form $s_b(r_b-t)$ and each $A$ leaf a line of the form $s_a(t-l_a)$, with all multipliers positive. Place distinct breakpoints in increasing order within the following gaps.

* For $B_0$, put its $r$'s after its last assigned sample and before the first $B_1$ sample, omitting this step if $B_0$ is empty.
* For $1\le i\le k$, use the gap just after the last $B_i$ sample and before the next sample. Put first the $l$'s of $A_i$, then the $r$'s of $B_i$, in their respective assignment orders.

A root win over $A_i$ requires $t<l_a$ and one over $B_j$ requires $t>r_b$. Thus these cuts have exactly the prescribed missing pairs. All maximal faces are witnessed at available samples. Just before the breakpoints for $A_i,B_i$, the last $B_i$ sample beats, at the root, all $B_0,\ldots,B_{i-1}$ and $A_i,\ldots,A_k$. At the final sample the root beats all $B$ leaves. These are the $k+1$ maximal independent sets.

It remains to set the positive multipliers. Within the $B$ list put the crossing of successive lines at a point $u$ between their assigned samples and strictly before the earlier breakpoint, possible by construction. Set
$$
 s_{b'}=s_b\,\frac{r_b-u}{r_{b'}-u}.
$$
This gives the later line a less negative slope. Within the $A$ list put each crossing $u$ between its two samples, which are both after all the $l$'s, and set
$$
 s_{a'}=s_a\,\frac{u-l_a}{u-l_{a'}}.
$$
The later line now has the larger positive slope. Successive comparisons show that every assigned leaf wins uniquely within its own list at its own sample. Each winning value is positive. At $A$ samples all $B$ values are negative. Multiply every $A$ line by a common sufficiently small positive constant so every $B$ winner still beats all $A$ lines at its assigned sample. This realizes all required leaf wins and preserves the root comparisons, proving (2). ∎

## 3. The cost of disjoint blocks

Partition the leaves into $m\ge1$ blocks of sizes $q_i\ge2$. A set generates $z$ exactly when it contains a whole block. Put $Q=\prod_i q_i$ and $D=\sum_i(q_i-1)$. Then
$$
 \boxed{\displaystyle p_1=Q,\qquad p_m=p_\infty=1+D.} \tag{3}
$$
Thus for $m$ pairs one copy requires $2^m$ tests and $m$ copies require $m+1$. The geometry and its least generators stay the same.

**One copy.** There are $Q$ copoints at the root. Each omits exactly one leaf in each block. Distinct such copoints are incomparable. The remaining copoints are all sets $X\setminus\{a\}$ for a single leaf $a$. Match each leaf to a distinct root copoint omitting it. To verify Hall's condition for a group of leaves, let $s_i$ be the number of selected leaves in block $i$. The fraction of root copoints adjacent to the selected group is at least $\max_i(s_i/q_i)$, which is at least $\sum_i s_i/\sum_i q_i$. Now $Q\ge\sum_i q_i$ since $uv\ge u+v$ for $u,v\ge2$, with the single block case immediate. The matching yields $Q$ chains, so (3) at one copy follows from the [chain formula](PROBES.md#4-what-happens-at-one-copy).

**The minimum at unlimited depth.** The [sphere bound](DUALITY.md#4-independent-blocks) gives $p_\infty\ge D+1$. Here is an explicit matching design. Let $g_{ij}$ be a row on the leaves, one at leaf $j$ in block $i$, $-1/(q_i-1)$ on the other leaves of that block, and zero outside. The root always scores zero. Use the rows
$$
 b=\sum_i g_{i,q_i},\qquad h_{ij}=2g_{ij}-g_{i,q_i}\quad(j<q_i).
$$
Finally divide the scores at every nonlast leaf by four on **every** row. Before this rescaling the sum on each block is zero for every row. After it a positive weighted sum is still zero by reciprocal rescaling. Thus a complete block always hides the root.

For a copoint omitting at least one last leaf, use $b$ once and $h_{ij}$ whenever the missing leaf of block $i$ is a nonlast $j$. This uses at most $m$ slots. In each block the missing leaf is positive and all other leaves are negative. When no last leaf is missing, just use the $m$ replacement rows. On its own block $2g_{ij}-g_{i,q_i}$ is positive only at $j$ and strictly negative elsewhere. This gives every root witness. Each nonlast leaf wins uniquely on its own replacement row. To expose a last leaf use $b$ and replace one leaf in **every other** block. The intended leaf scores one and the other positive scores are only $1/2$. All witnesses cost at most $m$. ∎

The [smaller constructions](BLOCK-CHECKS.md) attain the same minimum using at most $m-\min(\lfloor m/3\rfloor,\lfloor b/2\rfloor)$ slots when $b$ blocks have size two. For pairs alone this is $\lceil2m/3\rceil$. The optimal copy count with the minimum number of probes is not asserted here.

## 4. Intermediate budgets

For equal block sizes $q\ge2$ and $1\le N\le m$ we get
$$
 \max\{m(q-1)+1,\ N(q^{m/N}/e-1)\}
 \ \le p_N \le
 (N-s)q^a+s q^{a+1},
 \quad m=aN+s,\quad 0\le s<N. \tag{4}
$$

The lower bound uses (3) and the $q^m$ mutually incomparable root copoints. With $d$ rows the number of directions is at most the number of nonnegative counts of cost through $N$, bounded by
$$
 {d+N\choose N}\le \big(e(1+d/N)\big)^N .
$$
For the upper bound split the blocks into $N$ groups of $a$ or $a+1$ blocks. For each group use a one-copy design from (3) on that group alone, translating the root to zero and putting scores zero outside the group. An exposure of a leaf within its group already beats the root, so also beats all leaves outside. For a root copoint concatenate one appropriate test from each group. A complete block continues to hide the root on every word by the validity of its group design. This proves (4).

In particular for each fixed $q$, uniformly in $1\le N\le m$,
$$
 p_N=\Theta_q\big(Nq^{m/N}\big).
$$
Indeed when $q^{m/N}\ge2e$ the second lower bound is at least $Nq^{m/N}/(2e)$, and otherwise the first one is at least $N$. The upper bound is at most $qNq^{m/N}$. For pairs, the trade-off is exponential in $m/N$.

## 5. Some one-root geometries need exponentially many probes forever

The block compression is special. Write $B_n=\binom{n}{\lfloor n/2\rfloor}$. For large $n$,
$$
 \boxed{\displaystyle
 \frac{B_n}{20n^3}
 \ \le\ \max_\Delta p_\infty(C_\Delta)
 \ \le\ B_n .} \tag{5}
$$
In particular the worst growth is $2^{n-O(\log n)}$ even though **only the root** can ever be redundant.

For the upper bound use one coordinate for each facet $F$ of $\Delta$, equal to $-1$ on $F$ and $n$ on its complement, with zero at the root. Every face has a strict witness. For every nonface $I$ each coordinate sums to a positive value on $I$, so a word cannot be negative on all of $I$. Use Section 1 to expose the leaves, padding to two coordinates if necessary. Facets form an antichain and hence number at most $B_n$. Indeed a uniformly random permutation can have at most one of them as a prefix, and each has probability at least $1/B_n$.

For the lower bound vary independently which sets of size $\lfloor n/2\rfloor$ are faces, with all smaller sets faces and no larger ones. This gives $2^{B_n}$ different complexes.

For $d$ probes, all complexes (1) are determined by the signs of the square minors of the $n\times d$ matrix $V$ with rows $v_a$. To test a face take the selected rows of $-V$ together with the identity rows and ask whether a vector pairs positively with all of them. Perturbing a strict witness allows strict positivity in every coordinate. The minimal-dependence argument in [Probe counts, Section 7](PROBES.md#7-a-universal-size-bound-with-a-fixed-number-of-probes) decides this using minors, and the identity rows reduce each required minor to a signed minor of $V$ or a constant.

There are
$$
 M=\sum_{j\ge1}\binom nj\binom dj=\binom{n+d}{n}-1
$$
such minor polynomials, of degree at most $n$ in $nd$ variables, and $M\ge nd$. The [Alon–Scheinerman version of Warren's sign bound, Theorem 2](https://www.tau.ac.il/~nogaa/PDFS/warren4.pdf#page=3), including zeros, gives at most
$$
 \left(\frac{8 e n M}{nd}\right)^{nd}
$$
sign patterns. For $d\le2^n$, $\log_2 M\le n\log_2(n+d)\le n(n+1)$. Thus for all large $n$ the base-two logarithm of the count is at most $3n^3d$. Padding by duplicate rows of the experiment covers all smaller probe counts too. Taking $d=\lfloor B_n/(20n^3)\rfloor$ leaves a vanishing fraction of the $2^{B_n}$ complexes representable. This proves (5). ∎

The argument proves existence and a prevalence statement for this specified distribution. It does not provide an explicit family attaining the exponential lower bound.

## 6. Where the tractable case ends

For $d=2$ the chain graph criterion and (2) decide both existence and optimal cost by an interval calculation. For each fixed $d\ge3$, even with only generating pairs and triples, [the signed-pair construction](DEEP-HIGHER-SCORES.md) gives an $\exists\mathbb R$-complete recognition problem and realizable examples with doubly exponential minimum cutoff. The [lifted construction](DEEP-LIFTED-SCORES.md) describes the topology of the full space of numerical realizations for a related family. These assertions concern presentations of finite labelled geometries and have different hypotheses from the infinite-competitor bounds.
