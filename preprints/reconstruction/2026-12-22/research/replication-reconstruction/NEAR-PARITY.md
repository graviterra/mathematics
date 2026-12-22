# The size of a rule and the dimension of its first wins

**Graviterra** · Independent composition

[Guide](CONVEXITY.md) · [Eventual stabilization](FINITE-STABILIZATION.md) · [Uniform limit](FINITE-UNIFORM.md) · [The four-probe drop](FOUR-PROBES.md)

Let $d\ge2$. Use the [finite maximum $H$ and immediate-disappearance maximum $J$](ABRUPT.md). Write $C_d=\max_N H(d,N)$.

**Theorem 1.** For even $N\ge2(d-1)$, and also for odd $N\ge4d-7$ when $d\ge3$,
$$
 \boxed{2^d-d\ \le\ J(d,N)\ \le\ H(d,N)\ \le\ 2^d-2.} \tag{1}
$$
The upper bound in (1) holds at **every** positive finite budget. The [exact ceiling](CEILING.md) proves $C_d=2^d-2$ in every dimension $d\ge4$.

**Theorem 2.** Suppose $m$ rivals minimally hide a root through $N$ and it beats them all on some word of cost $N+1$. Let $W$ consist of the count vectors of **all** such winning words at cost $N+1$, and write $s=\dim\operatorname{aff}W$. Then
$$
 \boxed{m+s+1\le 2^d-1.} \tag{2}
$$
The bound is attained for $s=d-2$ at every even $N\ge2(d-1)$. For $d\ge3$ it is also attained for $s=d-1$ at $N=2(d-1)$. Both constructions give a single nontrivial rule followed by the identity. Thus the first case has the **exact** maximum $2^d-d$ among experiments with $s\ge d-2$ at these even budgets. The [full rank tradeoff](FRONTIER.md) gives the sharp result at every rank for $d\ge4$ and $N\ge9d+20$. The [formal proof](lean/README.md) establishes the improved global upper bound for at least two rivals and the first-win bound in terms of real linear rank. The constructions and the passage to affine dimension are written arguments.

## 1. Missing parity classes

As in [the proof of stabilization](FINITE-STABILIZATION.md#1-moving-an-empty-set-of-frequencies-to-a-prescribed-exit-time), take primitive contact vectors of an empty frequency polytope. These generate the extreme rays of their cone $D$. Every nonzero integer point of $D$ off those rays costs more than $N$.

If there are at least two contacts, choose a shortest such point $q$. It exists by adding two contacts. Its parity is nonzero by minimality. It cannot have the parity of any contact $v$, since $(q+v)/2$ would then be integral, shorter than $q$ and still off the extreme rays. Thus one further parity class is missing. This proves
$$
 H(d,N)\le\min\left\{\sum_{j=1}^{\min(d,N)}\binom dj,\ 2^d-2\right\}.
$$

**Refinement for a first win.** Use the [threshold relaxation](FINITE-HELLY.md#1-reduction-to-empty-polytopes) on the root's gains over the rivals. Each relaxed inequality is a homogeneous linear comparison on counts, with its old threshold lowered or unchanged on frequencies. There is still no simultaneous strict win at any old frequency, and each old contact satisfies every relaxed inequality weakly. Their shortest count vectors have $m$ different nonzero parities.

Every integer point of $\operatorname{conv}W$ has cost $N+1$ and satisfies every original and relaxed inequality strictly. An all-even point could be halved, giving an old win. A point with the parity of an old contact could be averaged with it, giving an integral strict win on the relaxed system of cost at most $N$ by integrality. Both are impossible.

A lattice polytope of dimension $s$ contains points of at least $s+1$ different parities. Among simplices on its lattice points of dimension $s$ choose one of minimum positive relative volume. Two vertices of the same parity would allow replacing one by their midpoint, halving the volume. The case $s=0$ is immediate. Applying this to $\operatorname{conv}W$ proves (2). The argument also applies to **any** nonempty subset of first winning words. If the first win occurs at a later time $T$, use the budget $T-1$. Minimality persists up to that point because each deletion already has a witness.

A second proof of the rank step explains the [Lean implementation](lean/TetraStereo/Replication/WinRank.lean). Choose one winner of minimum squared norm for each parity class. If some winner were outside their linear span, choose one of least squared norm among the exceptions. Its midpoint with the chosen representative of its parity is another integer winner, of strictly smaller squared norm by strict convexity. Both the midpoint and representative are in the span, forcing the exceptional vector into it as well. All winning vectors have the same nonzero coordinate sum, so their linear rank is $s+1$.

The argument gives a slightly finer count. Write $p_j$ for the number of first-win parities of weight $j$. Then $m+\sum_{j\le N}p_j\le P(d,N)$ because contact parities have weight at most $N$. At a next-copy exit it follows that $m+s+1\le P(d,N+1)$.

## 2. A cube and a second layer

Set $k=d-1$. Use integer coordinates $(r,z)\in\mathbb Z\times\mathbb Z^k$. Consider the two groups of rays
$$
 \begin{aligned}
  &(1,x) &&(x\in\{0,1\}^k),\\
  &(2,e_i-\mathbf1_S) &&(1\le i\le k,\quad
         \varnothing\ne S\subseteq\{i+1,\ldots,k\}).
 \end{aligned} \tag{3}
$$
There are $2^k+\sum_{i=1}^k(2^{k-i}-1)=2^d-d$ of them. In the section $r=1$ they are cube corners and half-integer points with one positive coordinate $1/2$, followed by some negative coordinates $-1/2$.

**All are extreme.** A cube corner with any coordinate one cannot use points from the second group in a convex representation. The zero corner is lexicographically least. A point from the second group has a coordinate $-1/2$ which forces all contributors to come from that group. Its $1/2$ then forces the same positive index, and every other coordinate is an endpoint among those contributors.

**Integral points at small heights.** At $r=1$ the only integer points in the cone are the cube corners. At $r=2$ an integer point with a negative coordinate must lie in the second group. The negative coordinate must equal $-1$ and excludes the cube. Among the contributing vectors from the second group, take the earliest positive index. The value there equals the total weight of contributors with this index, so integrality forces weight one. Every other coordinate is now an integral average of entries from $\{0,-1\}$, hence fixed. An integer point at $r=2$ with $z=0$ lies on the zero corner's ray. All remaining points at this height have $z\ge0$ nonzero.

We give unimodular maps to nonnegative physical counts below. Each map takes rays to rays, and normalizing by total physical cost identifies the rays with word frequencies. The integral inverse ensures that the analysis in $(r,z)$ sees every affordable frequency in their hull.

## 3. Even budgets and equality for $s=d-2$

Let $N=2B$, $B\ge k$. Map $(r,z)$ to the counts $(r,z_1+b_1r,\ldots,z_k+b_kr)$, where $b_1=B-k$ and $b_i=1$ for $i\ge2$. This is unimodular and nonnegative on all displayed vectors. The cost is $Br+\sum z_i$. The cube corners cost at most $B+k\le N$. The second group costs at most $2B$ because $S$ is nonempty.

At $r=2$, every unselected ray represented by an integer point costs at least $2B+1$, by Section 2. At $r=3$ each integral $z_i\ge-1$ and $z_1\ge0$, so cost is at least $3B-(k-1)>2B$. For $r\ge4$ the cost is at least $r(B-(k-1)/2)>2B$. Thus the selected frequencies are extreme and empty through $N$.

Choose all $k$ new points $(2,e_i)$ simultaneously. They cost $2B+1$ and each is the sum of two cube corners, so they add no new ray outside the cone. By the [criterion with prescribed winning words](ABRUPT.md#1-allowing-a-specified-winning-word), we obtain an immediate exit with at least $2^d-d$ indispensable rivals and all these first wins. The new points have affine dimension $k-1=d-2$. Inequality (2) forces both the size and dimension to be exact.

## 4. Odd budgets

Take $k\ge2$ and $N=2B+1$ with $B\ge2k-2$. Use (3) but replace $(1,e_k)$ by $(2,e_k)$. The new half-corner is extreme because, except for the zero corner and this half-corner, every point is lexicographically positive on the first $k-1$ coordinates. The other extremes persist on passing to the smaller hull. At $r=1$ the deleted corner cannot return. At $r=2$ the negative-coordinate argument still applies, since the new half-corner has no negative coordinates.

Use physical counts
$$
 \left(r,\ (z_i+b_i r)_{i<k},\ \sum_{i=1}^k z_i+b_k r\right),
$$
where $b_i=1$ for $2\le i<k$, $b_k=k-2$, and $b_1=B-1-2(k-2)$. This is unimodular by back substitution. These counts are nonnegative on the selected rays. The total cost is
$$
 Br+2\sum_{i<k}z_i+z_k.
$$
All old cube points cost at most $B+2k-1\le2B+1$. The half-corner costs $2B+1$. For a point of the second group the positive contribution is two and the negative contribution at least one in magnitude.

At $r=2$ the only nonnegative $z$ of cost within budget are zero and $e_k$. At $r=3$ every negative entry is at least $-1$. If one exists, some earlier coordinate is positive by lexicographic positivity of each nonzero contributor. Thus the cost is at least $3B+\min(0,5-2k)>2B+1$. For $r\ge4$ the continuous lower bound $r(B+\min(0,(5-2k)/2))>2B+1$ follows by checking the generators. The contact set is again empty and extreme. The new point $(2,e_1)$ costs $2B+2$ and is the sum of two retained cube corners. This proves the odd case of (1).

## 5. Full-dimensional first wins

Let $k\ge2$ and take the even design at $B=k$. Remove the cube point $(1,1,\ldots,1,0)$, leaving $2^d-d-1$ contacts. Prescribe all the previous first wins $(2,e_i)$ explicitly, and add
$$
 q=(1,\underbrace{1,\ldots,1}_{k-1},2)
$$
to the desired first wins. All have cost $2k+1$. They span dimension $k=d-1$ since the first $k$ have $r=2$ and $q$ has $r=1$.

We check the hull after including the prescribed wins. In the section $r=1$, all coordinates except the last are still in $[-1/2,1]$. The last is in $[-1/2,2]$ and equals two only at $q$. An integral point at height one with last coordinate zero or one must be a cube corner. The deleted corner cannot return, because fixing all earlier coordinates to one leaves only last values at least one. At height two, negative coordinates still force second-group points. The higher-height lower bounds in Section 3 remain valid.

The old second-group points remain extreme by a $-1/2$ coordinate. Zero stays lexicographically first. Any retained cube corner with a preceding one and last coordinate zero excludes the second group and the half-unit points by the preceding one, and then excludes $q$ by the last zero. A corner with last coordinate one and a preceding zero could use weight on $q$ at most half the weight on the second group to attain that preceding zero. Yet it needs weight on $q$ at least the weight on the second group to attain last coordinate one, since that group's last coordinates are nonpositive. Both weights must vanish. The half-unit points then cannot contribute either. Finally the all-ones corner is the lower endpoint of the segment left by fixing all preceding coordinates at one. This proves extremality of all retained contacts.

We have verified the prescribed-win criterion. The upper bound (2) forces the resulting rule to have exactly $2^d-d-1$ rivals. ∎

## 6. Scope

[The rigidity result](FIRST-WINS.md) extends the sharp first-win construction to all sufficiently large odd budgets. It also shows that the first winners in Section 3 are forced and gives an explicit [six-probe example with 58 rivals](checks/six-probes-ten.json).

The bounds concern the number of labels indispensable to hide **one** root. They are different from the total number of extreme points of an arbitrary closed set. The dimension counts the affine span of the winning count vectors, so permuting the letters of a word has no effect. No margin lower bound is imposed. See [winning margins](MARGINS.md) for that additional constraint.
