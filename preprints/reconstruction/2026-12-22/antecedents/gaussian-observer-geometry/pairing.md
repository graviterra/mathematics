# The exact range on two fair bits

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Let $Z,W$ be independent fair bits, let $X=Z\land W$, and put
$h=h_2(1/4)=2-\tfrac34\log_2 3$. Write $F_P$ for the positive unit-time
flag of a report $P$ and $[P,Q]=\langle F_P,F_Q\rangle$. We use bits, so
the natural-unit scores are divided by $\sqrt{\log 2}$ and pairings by
$\log 2$.

**Local theorem.** Restrict the coordinate universe to these two bits and
their subsets. Include all fifteen partitions on the four outcomes, all
real jump times, every permutation of the outcomes and every replication
that fits. Under (O1)–(O7), (A2) and (A3) of the
[Gaussian flag framework](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11),
the set of possible values of $k=[X,Z]$ is exactly

$$
\boxed{\displaystyle
\frac{2h}{3}-\sqrt{\frac{h(1-2h/3)}{3}}
\ \le k\le\ \frac h2 .}
$$

The endpoints are approximately $0.188480754$ and $0.405639062$ bits.
By comparison, the parity $Z\oplus W$ pairs to zero with $Z$ in every
such model. Those two bits are independent coordinates after a permutation
of the four outcomes. The AND question singles out one outcome and has
no such representation with $Z$.

The restriction matters. A second disjoint copy of the **whole pair** is
unavailable. See [the full-support question](full-pairing.md) for what
survives on larger supports. This is a written proof over $\mathbb Q$.
It makes no claim about the further local arithmetic axioms or a Lean
verification.

## 1. Necessary bounds

Let $T$ be the full report and $J=(X,Z)$, whose cell sizes are $2,1,1$.
By the chain law $H(J)=3/2$, $[X,J]=h$ and $[Z,J]=1$. For $a,b>0$
form $S=aF_X\boxplus bF_Z$, where $\boxplus$ is twice the flag midpoint.
The [rank interpolation identities](strictness.md#1-geometric-assumptions-and-identities)
and Cauchy–Schwarz for the two-flag law give

$$
(ah+b)^2\le \langle S,F_J\rangle^2
\le \tfrac32\|S\|^2
=\tfrac32(a^2h+2abk+b^2).
$$

Consequently

$$
k\ge \frac{2h}{3}
-\frac12\left(\frac ab h(1-2h/3)+\frac b{3a}\right).
$$

Choosing $a/b=1/\sqrt{3h(1-2h/3)}$ proves the lower bound. For the
upper bound, swapping the bits fixes $X$ and gives $[X,W]=k$.
Disjoint addition and superadditivity give

$$
h=[X,T]=\langle F_X,F_Z\boxplus F_W\rangle\ge 2k.
$$

## 2. Realizing every value

We vary the [two-bit fibre construction](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-filtration/TWO_BITS.md).
Its three lines distinguish the balanced questions. We give all four
single-outcome questions a fourth line. On a chain passing through both
a $2+1+1$ partition and a $3+1$ partition the two radial contributions
have opposite signs. Allowing their sum to pass through zero is essential
for the chain law.

### The parameters and the four lines

Take

$$
0\le s\le s_{\max}=\frac{\sqrt{12h-8h^2}-h}{3},\qquad
v_s=h-\frac{h^2}{2}-\frac{(h+s)^2}{4}-\frac{s^2}{2}.
$$

Here $4v_s=4h-3h^2-2hs-3s^2$ is nonnegative on this interval and
vanishes at its right endpoint. Let $C,D,E,R$ be independent centred
normals of variances $1/2,1/4,v_s,1/2$, respectively, with $E=0$ when
$v_s=0$. Include an independent uniform $\sigma\in S_3$. The base of
the measurable fibres has the law of $(C,D,E,|R|,\sigma)$.

Write $B_1,B_2,B_3$ for the partitions of $Z,W,Z\oplus W$, respectively.
In $V=\mathbb Q^3/\mathbb Q(1,1,1)$ use $L_i=\mathbb Q\bar e_i$ and
let $\rho$ permute the three coordinate classes. Set

$$
L_0=\mathbb Q(\bar e_1-\bar e_2),\qquad
L_*=\rho(\sigma)L_0.
$$

The three $L_i$ are distinct, and $L_0$ differs from each. The set
$\{L_1,L_2,L_3\}$ is invariant under $\rho$, so $L_*$ always differs from each of them.
For an outcome permutation $g$ let $\pi(g)$ be its induced permutation
of the three balanced partitions. Act on the base by
$\sigma\mapsto\pi(g)\sigma$, leaving the other variables unchanged,
and take vectors to the new fibre by $\rho(\pi(g))$. This measure-preserving
action transports both the indexed lines and $L_*$.

### A signed coordinate on each chain

Use the following centre $m_P$ and signed coefficient $r_P$ for each
partition. In the second row $B_i$ is the unique balanced coarsening,
obtained by merging the two singleton cells. Write $U$ for any partition
with one singleton and one triple.

| Partition | Count | Entropy | $m_P$ | $r_P$ | High line when nonscalar |
|---|---:|---:|---|---:|---|
| Full $T$ | 1 | $2$ | $2C$ | $0$ | |
| $2+1+1$ | 6 | $3/2$ | $3C/2+D$ | $1/2$ | $L_i$ |
| $B_i$ | 3 | $1$ | $C$ | $1$ | $L_i$ |
| $U$ | 4 | $h$ | $hC+(h+s)D+E$ | $-s$ | $L_*$ |
| Trivial | 1 | $0$ | $0$ | $0$ | |

On one chain every positive coefficient uses the same $L_i$, since the
only possible balanced partition below a $2+1+1$ partition is its balanced
coarsening. Every negative coefficient uses $L_*$. In particular there
are at most two rays on any one chain.

Write a path on the full support with successive partitions
$P_1=T,P_2,\ldots,P_n$ before the final trivial partition. Let the jump
out of $P_j$ occur at $t_j$, with $t_1<\cdots<t_n$. Set

$$
(m_x,r_x)=t_1(m_T,0)+
\sum_{j=2}^n(t_j-t_{j-1})(m_{P_j},r_{P_j}).
$$

This allows negative jump times. The two scores are
$m_x\pm |r_x|\,|R|$. The high line is $L_i$ for $r_x>0$ and $L_*$
for $r_x<0$. At a threshold $a$ take $V$ if $a$ is at or below the
lower score, the high line if $a$ lies strictly above the lower score
and at or below the higher score, and zero otherwise. Coincident scores
give a scalar flag with no middle step. These are decreasing,
left-continuous filtrations with the required limits and finite second
moments. Use the usual extension by a jump at zero on unused bits.
Assign the zero flag to inadmissible paths if a map on all paths is required.

### Ranks and midpoints

Take the rational vector space of measurable sections of $V$ modulo
almost-everywhere equality. A measurable field of subspaces of $V^d$
represents its full space of sections in arity $d$. Use half the expected
fibre dimension and, for relative dimension, half the expected dimension
of $A/(A\cap B)$. Start with zero and the flag steps above. Close under
sums, intersections and matrix images and inverse images, then take the
metric closure in every arity using half the expected dimension of
$(A+B)/(A\cap B)$. This gives (A3).

Indeed the possible subspaces in each fibre arity are countable over
$\mathbb Q$. All operations are measurable, and enumerating candidate
vectors gives measurable lifts whenever a lift exists. The metric is
bounded above and below by positive multiples of the probability of
disagreement. A Cauchy sequence has a subsequence eventually constant
almost surely, giving a limit, and the operations are continuous since
their outputs agree wherever their inputs agree. The dimension identities
hold fibrewise, and monotone sequences stabilize almost surely in finite
dimension, so dominated convergence gives the monotone limit rule. The
action above preserves this closure and its ranks.

In each fibre two flags split in a common basis. Equal high lines match
the high scores to each other. Distinct high lines form a basis and match
each high score to the other low score. A scalar flag permits either
choice. Thus for centres $c,c'$ and nonnegative radii $d,d'$ the squared
distance is the expectation of

$$
(c-c')^2+
\begin{cases}
(d-d')^2&\text{on the same ray},\\
(d+d')^2&\text{on distinct rays}.
\end{cases}
$$

This also applies to arbitrary test filtrations. Choose nested fibre
representatives at rational thresholds off a single null set and take
left limits. Left continuity recovers each real step, and the filtration
limits and second moment conditions give finite scores almost surely
with integrable squares.

The centre has the ordinary midpoint on the real line. The radius has
the midpoint along the path on its ray or through the common origin.
For a test on the two endpoint rays the squared midpoint inequality is
the Euclidean identity. With endpoints on different rays and a test
of radius $u$ on a third, the slack is $2u\min(d,d')$. With both
endpoints on the same ray and the test on another, two rays again suffice.
Integration gives the inequality against every test flag. Twice the
midpoint therefore adds scores in a common splitting whenever the
resulting flag is in the distinguished space. In the addition and lift
identities below the explicit path formulas give that membership.

### Gaussian laws, equivariance and scaling

For any two paths $x,y$, the matching of their high lines is deterministic
whenever both radii are positive. In particular changing $\sigma$ never
changes whether two lines agree. The intersection rank at two thresholds
is the average of the two matched joint indicators. Restoring the independent
fair sign of $R$ gives exactly the joint upper tails of

$$
\bigl(m_x+|r_x|R,\ m_y+\epsilon|r_y|R\bigr),
$$

where $\epsilon=1$ for matching lines and $-1$ for distinct lines.
This proves (O3), including singular Gaussian laws. The permutation
action transports all steps as prescribed by (O1). Positive scaling of
all jump times multiplies the two scores by that factor, proving (O4).

For paths comonotone on the full two-bit support, both chains sit in
one chain. The joint law can
then be written with **signed** scores $m_x+r_xR,m_y+r_yR$ even if
the two coefficients have opposite signs. The table gives variance
$H(P)$ for each $m_P+r_PR$, by the choice of $v_s$ in the singleton
row. Covariance with $2C$ also equals $H(P)$. Apart from equality,
the trivial partition and the full partition, the only comparable pairs
are a $2+1+1$ partition with a coarser $B_i$ or $U$. Their covariances
are respectively

$$
\frac34+\frac14=1,\qquad
\frac{3h}{4}+\frac{h+s}{4}-\frac{s}{4}=h.
$$

Hence on this chain every covariance is the smaller entropy. The
entropy quantile of $x$ is

$$
t_1\mathbf 1_{(0,2]}+
\sum_{j=2}^n(t_j-t_{j-1})\mathbf 1_{(0,H(P_j)]}.
$$

The same bilinear expansion gives the quantile inner product for every
comonotone pair. This proves (O2) on the full support. In particular
cancellation of the signed coefficient at zero introduces no change
in the chain metric.

### Smaller supports, disjoint addition and lifts

Put $A=C+|R|$, $B=C-|R|$. These are the decreasing rearrangement of
the independent standard normals $C+R,C-R$. In the fixed splitting
$(L_1,L_2)$ a path of jump time $t$ on bit 1 has weights $(tA,tB)$
for every real $t$. For $t>0$ the unused bit jumps at zero, leaving
$B_1$. For $t<0$ the first jump leaves $B_2$ until zero, giving
$2tC-tB=tA$ on $L_1$ and $2tC-tA=tB$ on $L_2$. At zero both
weights vanish. Bit 2 has weights $(tB,tA)$. The covariance of jumps
$p,q$ on the same bit is $pq$, even for opposite signs, giving (O2)
on that support. The empty support gives the zero flag.

The product path for times $p,q$ on bits 1 and 2 loses one bit at
$\min(p,q)$ and the other at $\max(p,q)$, with a single jump in case
of equality. Its weights $(pA+qB,pB+qA)$ are the sums in the fixed
splitting. This proves (O5), including all signs and the identity with
the empty support. Translation of all times by $b$ adds the common
scalar $2bC$ on the full support and adds $(bA,bB)$ or $(bB,bA)$ on
the appropriate one-bit support. These are the respective full-report
translations for $b\ge0$, and simultaneous translation preserves
distances for every real $b$. This proves (O6).

### Independence and replication

For (A2), every matrix construction on bit 1 has components $S(A),S(B)$
for the same measurable subspace function $S$ in the fixed splitting.
This holds for steps and persists under each allowed operation. Bit 2
gives $Q(B),Q(A)$. In each component the matrices satisfying both the
column and the row conditions form the tensor product of the two scalar
subspaces. Its normalized dimension after combining components is

$$
\tfrac12\mathbb E\bigl[
\dim S(A)\dim Q(B)+\dim S(B)\dim Q(A)\bigr]
=\mathbb E\dim S(G)\,\mathbb E\dim Q(G)
$$

for a standard normal $G$, by the rearrangement identity. This is the
product of the separate normalized dimensions. A construction on the
empty support is a fixed rational subspace tensored with $V$. A rational
basis change gives independence with every other support in that case.

For (O7), transport of coordinate equality relations preserves each
block's cardinality. A block using both bits can occur only once.
Without duplication the permitted transports reduce to relabeling, and
empty blocks contribute no jumps. The only remaining case duplicates
one bit onto the two available bits. For arbitrary rational matrix
columns $v_i$, thresholds $a_i$ and singleton jump times $t_i$, put

$$
f(z)=\operatorname{rank}_{\mathbb Q}\{v_i:t_i z\ge a_i\}.
$$

The original matrix sum has normalized dimension
$\tfrac12\mathbb E[f(A)+f(B)]$. Duplication uses $t_i/\sqrt2$ on
each bit, hence gives $\mathbb E f((A+B)/\sqrt2)$. Both equal
$\mathbb E f(G)$ since $(A+B)/\sqrt2=\sqrt2 C$ is standard normal.
This verifies the matrix rank identity for all internal replications.

### The value and the extension obstruction

The high lines of $X$ and $Z$ differ when $s>0$. Their centres have
covariance $h/2$ and the opposite radial contributions subtract $s/2$.
The same formula holds for the scalar case $s=0$. Thus

$$
[X,Z]=\frac{h-s}{2}.
$$

At $s=0$ this recovers the published two-bit construction, with the
unused $\sigma$ coordinate immaterial. At $s=s_{\max}$ it gives the
lower endpoint in §1. Linear variation of $s$ fills the interval.

Every model in this family gives all four $U$ partitions the same
flag. For distinct singleton questions $U,U'$ this gives $[U,U']=h$,
whereas their joint report has cell sizes $2,1,1$ and
$I(U;U')=2h-3/2<h$. The [full-support information bound](information.md)
therefore excludes every one of these models as an unchanged restriction
of a full model. This argument concerns the whole assignment of flags.
It leaves open which individual values of $k$ can occur in other
assignments on larger supports.
