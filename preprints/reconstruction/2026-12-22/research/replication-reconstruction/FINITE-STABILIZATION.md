# Exact stabilization at fixed dimension

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Discrete Helly numbers](FINITE-HELLY.md) · [One more copy](ABRUPT.md) · [The large-dimension limit](FINITE-UNIFORM.md)

Use $d$ additive probes and all nonempty words through budget $N$. Let $H(d,N)$ be the largest size of a minimal premise hiding a new label. Let $J(d,N)$ be the largest such size when the only nontrivial rule at $N$ uses this premise and the closure at $N+1$ is the identity.

**Theorem 1.** For $d\ge2$ put $C_d=\max_{M\ge1} H(d,M)$. This is a maximum by the integer parity bound $H\le2^d-1$. Then
$$
 \boxed{J(d,N)=H(d,N)=C_d\quad\text{for all sufficiently large }N.} \tag{1}
$$
More quantitatively, there is an absolute constant $c$ such that for every $d\ge2$ and $M\ge1$,
$$
 T\ge cM^4\quad\Longrightarrow\quad J(d,T-1)\ge H(d,M). \tag{2}
$$
This transport bound uses a witnessing budget and applies to any old maximizing example. The separate [explicit construction](CEILING.md) gives $C_d=2^d-2$ for $d\ge4$ and a sufficient cutoff linear in $d$. The [four-probe examples](FOUR-PROBES.md) disprove monotonicity.

**Theorem 2.** In dimensions two and three the exact answer at every finite budget is

| Probes | $N=1$ | $N=2$ | $N\ge3$ |
|---|---:|---:|---:|
| $J(2,N)=H(2,N)$ | 2 | 2 | 2 |
| $J(3,N)=H(3,N)$ | 3 | 4 | 5 |

With one probe the ordering never changes, $H(1,N)=1$ and a nontrivial disappearing rule is impossible.

At unlimited budget the largest minimal premise is $d$. For example, for three probes the finite maxima tend to five while the unlimited maximum is three. In (1) we choose an experiment to suit the exit time. One fixed finite table reaches its permanent closure at a finite time.

## 1. Moving an empty set of frequencies to a prescribed exit time

By [the empty-polytope equivalence](FINITE-HELLY.md#1-reduction-to-empty-polytopes), an optimal example at $M$ gives $m=H(d,M)$ frequency points in convex position. Their convex hull contains no other frequency available by $M$. Use primitive count representatives $v_1,\dots,v_m$ and let $D$ be the cone they generate. A count vector in $D$ normalizes to a point of the hull, and conversely. The $v_i$ represent extreme rays of $D$.

There are at least two such rays, since two adjacent frequencies in a coordinate edge suffice. Put $L$ equal to the smallest length of an integer vector in $D$ that is nonzero and off the selected rays. Then
$$
 M<L\le2M,
$$
using $v_1+v_2$ for the upper bound. Let $F$ be the nonempty finite set of those vectors of length $L$. They are primitive by minimality.

The key is to change the cost of each old coordinate to a positive integer $\lambda_i$ with $\gcd(\lambda_i)=1$. Then $\lambda$ is the vector of column sums of a nonnegative unimodular matrix $A$. Indeed, while two coordinates are unequal, subtract the smaller from the larger. This preserves the gcd and ends at the all-ones vector. Reverse these steps by column additions starting at the identity.

Choose $q\in F$ of largest Euclidean norm. We will find such a $\lambda$ satisfying
$$
 \lambda\cdot q=T,\qquad
 \lambda\cdot v>T\ (v\in F\setminus\{q\}),\qquad
 \left\|\lambda-\frac TL\mathbf1\right\|_\infty
 < \frac{T}{2L(L+1)}. \tag{3}
$$
The last condition implies that all old representatives cost less than $T$, while all vectors of length at least $L+1$ cost more than $T$.

Use the transformed counts $Av_i$ and $Aq$. They are nonnegative integers, and their lengths are the prescribed costs. Every integer vector of length at most $T-1$ in the transformed cone pulls back by $A^{-1}$ to an integer vector in $D$. By (3) it has to be on a selected ray or zero. Thus the transformed frequencies are again extreme and empty at budget $T-1$. The new frequency of $Aq$ is in their hull and off their rays. It first becomes available at cost $T$ because unimodular maps preserve primitivity. Adding it preserves the hull and all its extreme points. The [prescribed winning-word criterion](ABRUPT.md#1-allowing-a-specified-winning-word) now gives (2). Taking $M$ maximizing $H(d,M)$ proves (1).

For $d=2$ the table in Theorem 2 follows directly. Points on a line admit at most two in convex position. The frequency of $(T-1,1)$ lies strictly between two adjacent frequencies in the old ordered list for $T\ge2$. These old points and this new one give the criterion just used. Thus it remains to prove (3) for $d\ge3$.

## 2. A near-uniform integral change of cost

Write $T=tL+r$ with $0\le r<L$. Choose an integer vector $b$ with $q\cdot b=r$ and $\|b\|_\infty<L$. Indeed Bézout gives a solution. Reducing each entry modulo $L$ into $[0,L-1]$ changes its pairing with $q$ to $r+hL$ for some $0\le h\le L-1$. Subtract $h\mathbf1$.

We use two vectors perpendicular to $q$. The first,
$$
 u=\|q\|_2^2\mathbf1-Lq,
$$
satisfies $\|u\|_\infty\le L^2$ and for every $v\in F$,
$$
 u\cdot(v-q)=L(\|q\|_2^2-q\cdot v)
 \ \ge\ \tfrac L2\|v-q\|_2^2
$$
by the choice of $q$. For the second take a nonzero primitive integer vector $a$ with $\|a\|_\infty\le2\sqrt L$. To find one, set $s=\lceil\sqrt L\rceil$ and evaluate $q\cdot x$ on the $(s+1)^3$ vectors with first three coordinates in $\{0,\ldots,s\}$ and the rest zero. There are at most $Ls+1$ answers. Take a nonzero difference with pairing zero and divide by its gcd.

Set
$$
 B=\left\lceil 2+\frac{4T^{1/8}}{\sqrt L}\right\rceil,\qquad
 \lambda=t\mathbf1+b+Bu+\ell a,\quad 0\le\ell\le T^{1/8},\quad\ell\in\mathbb Z.
$$
For every such choice $\lambda\cdot q=T$. For a different $v\in F$ the vector $w=v-q$ has $\|w\|_1\le\|w\|_2^2$ by integrality. Thus
$$
 \lambda\cdot w\ge
 (BL/2-(L-1)-2T^{1/8}\sqrt L)\|w\|_2^2>0.
$$
Uniformly in $\ell$ the distance from $(T/L)\mathbf1$ in maximum norm is
$O(L^2+L^{3/2}T^{1/8})$ with an absolute constant. After division by $T/L^2$ this is $O(L^4/T+(L^4/T)^{7/8})$. Hence the final inequality of (3) holds whenever $T\ge c_0L^4$ for a sufficiently large absolute constant $c_0$.

**Primitivity.** Every common prime divisor of the entries of $\lambda$ must divide $T$. For each prime dividing $T$ at most one residue class of $\ell$ can make all entries divisible by it, because $a$ is primitive. If $k$ is the number of distinct prime divisors of $T$, inclusion-exclusion and the Chinese remainder theorem leave at least
$$
 (\lfloor T^{1/8}\rfloor+1)2^{-k}-2^k
$$
choices. Indeed each intersection of the forbidden classes has its expected count up to an error at most one, and the surviving fraction is at least $2^{-k}$. This is positive for all sufficiently large $T$, since $T\ge k!$ implies $4^k=T^{o(1)}$. Enlarge $c_0$ to cover the threshold. As $L\le2M$, (2) follows with $c=16c_0$. ∎

### A long interval with the very same optimal rule

Suppose $M$ attains $C_d$, and fix any $\alpha$ with $M/L<\alpha<1$. For all sufficiently large prescribed exits $T$ the **same table** has a single premise of size $C_d$ throughout
$$
 \lceil\alpha T\rceil\le N\le T-1,
$$
then identity at $T$. Here it is enough to take $d\ge3$.

Indeed the construction has $\lambda=(T/L)\mathbf1+o(T)$ for fixed $M$. All transformed contacts are available by $\lceil\alpha T\rceil$. In the proof of the [prescribed winning-word criterion](ABRUPT.md#1-allowing-a-specified-winning-word), at least one inequality per contact survives minimization. There can be no others, since this would exceed $C_d$. Each contact therefore strictly satisfies every inequality other than its own and fails its own. The small strict shift in that proof makes these the required deletion witnesses and strict wins for the rivals. They persist throughout the indicated interval, while the root stays blocked. This strengthens stabilization of the two numerical maxima.

## 3. Why three probes never need six rivals

Let $v_i$ be primitive representatives of an empty frequency set, as before. The lattice polytope
$$
 Q=\operatorname{conv}(0,v_1,\ldots,v_m)
$$
has no lattice points except its vertices. Indeed every nonzero lattice point in it has cost at most the old budget, hence lies on a selected ray. Extremality of that ray puts the point on $[0,v_i]$, and primitivity leaves only $v_i$. Each selected ray is extreme in the cone on $Q$.

If $d=3$ and $m\ge3$, $Q$ is three-dimensional, since otherwise the frequencies lie on a line. [Howe's theorem, stated as Theorem 1.2 by Treutlein](https://arxiv.org/pdf/0809.1787#page=2), places all vertices of this empty lattice polytope in two consecutive lattice planes. Take the height of the origin to be zero and the other level to be one.

At most two nonzero rays are in the lower plane, since the cone there is pointed and at most two-dimensional. At most four vertices are in the upper plane, by the midpoint argument modulo two in that plane's rank-two lattice.

Suppose four are upstairs. Their empty lattice quadrilateral is a parallelogram. To see this, every triangle of three of its vertices is unimodular. An empty lattice triangle with a vertex translated to zero must be unimodular, since otherwise the half-open parallelogram of its edge vectors would contain a nonzero lattice point. This point or its reflection through the parallelogram center would give an extra point in the triangle. Now put one diagonal at $0,e_1$ and a third vertex at $e_2$ in lattice coordinates. The fourth is $(b,-1)$ for an integer $b$, and the diagonals meet in their interiors, so $0<b<2$. This proves the parallelogram assertion.

A nonzero lower ray $u$ would contradict extremality upstairs. At some vertex $w$ of the parallelogram the two outgoing edges span a cone containing $-u$, since the four such cones cover the plane of directions. Then $w-\epsilon u$ belongs to the parallelogram for small positive $\epsilon$. The expression $w=(w-\epsilon u)+\epsilon u$ contradicts the extreme-ray property of $w$. Thus either there are at most three vertices upstairs and two nonzero rays downstairs, or just the four upstairs. This proves $H(3,N)\le5$.

The [cube with two anchors](ABRUPT.md#3-at-least-as-many-slots-as-probes) supplies five contacts and a new winning frequency for every $N\ge3$. The first two budgets follow from [the small-budget formulas](FINITE-HELLY.md) and $J=H$ when $N<d$. ∎

## 4. What remains open here

The [exact ceiling](CEILING.md) determines $C_d$ for every $d$, and the [first-win theorem](FRONTIER.md) treats every rank at sufficiently large budgets. The earliest optimizing budget in general and $J(d,N)=H(d,N)$ at every intermediate budget remain open here. The stabilization, transport and low-dimensional arguments in this note are written proofs. The [formal upper bounds](lean/README.md) are independent of Howe's theorem and of this transport.
