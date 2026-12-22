# How score levels and the choice of channel affect recovery

**Graviterra** · Independent composition

[Overview](README.md) · [Tensor filtrations](FILTRATIONS.md) · [Integer lattices](ARITHMETIC.md)

Two choices change the answer to the reconstruction question. How many
different scores can one test give? Which tests may we concatenate before
taking the maximum over alternatives?

* In a single channel, binary tests recover the maximal alternatives in
  an order. Three score levels already allow a first separation at
  degree $2^r-1$ with $r$ primitive tests.
* Across channels that must be read separately, even binary tests can
  realize **every finite closure operation with closed empty set**.
  A coloring criterion below gives the minimum number of such channels.

These are written results for finite sets. All closures are relative to
the specified set of possible alternatives.

## 1. What a channel permits

Let $X$ be a finite nonempty set. A primitive test $f$ assigns each
$x\in X$ a real score, optionally allowing $-\infty$. Within one channel
we may concatenate any list of primitive tests. A word
$w=(f_1,\ldots,f_n)$ scores $b_w(x)=\sum_j f_j(x)$, with $-\infty$
absorbing. Its degree is $n$. We observe

$$
h_A(w)=\max_{a\in A} b_w(a),\qquad
\gamma(A)=\{x\in X:b_w(x)\le h_A(w)\text{ for every allowed }w\}.
$$

The maximum over the empty set is $-\infty$. Include a constant zero
test if necessary to distinguish the empty set. This affects no
nonempty comparison. The map $\gamma$ is extensive, monotone and
idempotent, since $h_{\gamma(A)}=h_A$. A set $D$ is closed if
$\gamma(D)=D$. When a score has only one possible value it counts as
one level.

The **profile** of a point is the vector of its primitive scores.
Distinct points can have the same profile in a given channel.
The single-channel argument behind uniqueness is useful here. Suppose
$x,y\notin\gamma(A)$ each become hidden when the other is added to
$A$. A word $w$ strictly exposing $x$ over $A$ must give $x,y$ the
same finite score. For any test $f$ finite on at least one of $x,y$,
concatenate $N$ copies of $w$ with $f$. For large $N$ the finite side
beats every member of $A$. Mutual hiding again forces equality, so
$f(x)=f(y)$. Thus $x,y$ have identical profiles. After identifying
identical profiles, this is the **anti-exchange axiom**. A finite
closure with closed empty set and this axiom is a convex geometry.

**Binary tests.** Suppose each primitive test in a channel has at most
two levels. Put $x\preceq y$ when $f(x)\le f(y)$ for every primitive
test. Then

$$
\gamma(A)=\{x:\exists a\in A,\ x\preceq a\}.
$$

Indeed, if there is no such $a$ and $A$ is nonempty, choose for each
$a$ a test giving $x$ a strictly higher score. Each selected test attains
its global maximum at $x$. Concatenating them beats all of $A$ in at
most $|A|$ slots. The converse follows by summing inequalities.
The relation is a preorder, becoming a partial order after identifying
ties. Every preorder occurs by testing membership in each principal
upper set. The resulting downset determines its maximal profiles.

## 2. The constraint from a minimal dependency

A **rooted circuit** $(B,z)$ consists of $z\notin B$ with
$z\in\gamma(B)$ and $z\notin\gamma(B')$ for every proper subset
$B'\subset B$. In particular $B$ is nonempty.

**Circuit rule.** In a single channel, every test score $f$, including
a composite score, satisfies

$$
 f(z)<\max_{b\in B}f(b)
 \quad\text{or}\quad
 f\text{ is constant on }B\cup\{z\}. \tag{1}
$$

*Proof.* A strict win by $z$ is impossible. If $z$ ties the maximum
and some $b\in B$ scores strictly less, choose a word exposing $z$
over $B\setminus\{b\}$. Append many copies of $f$. The strict wins
against the other members persist, and the deficit at $b$ eventually
beats any initial advantage it had. This contradicts hiding by $B$. ∎

The rule has a converse for **designing scores from rankings**.
Suppose a target closure has closed empty set. Give finitely many
rankings with ties, each satisfying (1) on its rooted circuits, such
that for every $z\notin\gamma(A)$ some ranking puts $z$ strictly above
all of $A$. Number the levels in each ranking increasingly from zero.
Assign level $j$ the score $M^j$ for an integer $M>|X|$. The target
closure is then realized, and the primitive tests already suffice.

Indeed, in each circuit and for every ranking the **uniform average**
of the new scores on $B$ dominates the score at $z$. Either they all
tie, or one term is at least $M$ times the score at $z$. The same
average works after any concatenation. Every dependency of a point
outside $A$ on $A$ contains a minimal one, so no intended dependency
is lost. Each intended nondependency already has a one-slot witness.

This rescaling concerns realizability. Arbitrary numerical assignments
with the same rankings need not preserve dependencies. For background
on strict order representations and exponential coordinates see
[Richter and Rogers, Theorems 2–3](https://arxiv.org/pdf/1502.01941#page=3).

## 3. An exact count when degree one must suffice

Fix a finite convex geometry $\gamma$ on $X$. A **copoint** $C$ is a
closed set maximal among the closed sets avoiding some specified
point $z$ outside it. Such sets suffice to test every nondependency.
If $z\notin\gamma(A)$, extend $\gamma(A)$ to a maximal closed set
avoiding $z$.

Allow any number of primitive tests in a single channel. Require both
the primitive tests alone and all concatenations to give $\gamma$.
Under this requirement the minimum possible maximum number of levels
of a primitive test is

$$
\boxed{\max_{C\text{ a copoint}} h(C).}
$$

Compute $h(C)$ by starting with $S=X$ and proceeding as follows.

1. Draw the arrows $x\to b$ for every circuit $(B,x)$ contained in
   $S$ and every $b\in B$.
2. Let $U$ be the set of points of $S$ with no directed path to $C$.
   Paths of length zero count. Assign $U$ the highest remaining level.
3. Replace $S$ by $S\setminus U$ and recompute the arrows. Stop when
   $S=C$, assigning $C$ one final bottom level if nonempty.

The total number of nonempty levels is $h(C)$. If $C=\varnothing$,
the first removal takes all of $X$.

*Why the procedure works.* A maximal proper closed subset $H$ of a
closed $S$ misses just one point. Otherwise two points of $S\setminus H$
would each generate $S$ when added to $H$, contradicting anti-exchange.
When $C\subsetneq S$, take such an $H$ containing $C$. The omitted
point has no outgoing circuit arrow in $S$, so $U$ is nonempty.
Every circuit in $S$ rooted in $U$ has all its premises in $U$ by the
path definition. This also proves $S\setminus U$ is closed, since any
failure inside $S$ would contain a minimal dependency. The starting
set $S$ is closed, so induction applies throughout.

For any circuit, when its root is removed, either some premise was
removed earlier and has higher rank, or all its premises go with the
root. The same conclusion holds if the root is in the bottom level.
Thus the constructed ranking satisfies (1). Using one such ranking per
copoint and the preceding rescaling proves the upper bound.

For the lower bound, a primitive test must expose $z$ above its copoint
$C$. Its strict sublevel set below $f(z)$ is closed, contains $C$ and
avoids $z$, so is exactly $C$. All outside points must therefore lie
strictly above all of $C$. In any current $S\supsetneq C$, a point of
maximum score forces every outgoing circuit neighbor to tie by (1).
Hence its entire reachable set has that score, so each maximizing
point belongs to $U$. Removing $U$ loses at least one distinct level
of the test. This gives the required lower bound, counting also the
bottom level if present.

## 4. Three levels can require exponentially many slots

The requirement that degree one suffice is essential. Let $r\ge2$.
Use the $r$ coordinate scores on a set of $2r+1$ points in
$\{0,1,2\}^r$ given by

$$
\begin{aligned}
 x_i&=(\underbrace{2,\ldots,2}_{i},
           \underbrace{1,\ldots,1}_{r-i})
                    &&(0\le i\le r),\\
 a_i&=(\underbrace{2,\ldots,2}_{i-1},0,
           \underbrace{1,\ldots,1}_{r-i})
                    &&(1\le i\le r).
\end{aligned}
$$

Set $C=\{a_1,\ldots,a_r\}$. For a word with counts $c_j$ the
candidate $x_0$ scores strictly higher than every member of $C$ exactly
when

$$
 c_i>\sum_{j<i}c_j\qquad (1\le i\le r).
$$

The least possible counts are $1,2,4,\ldots,2^{r-1}$. Thus the first
separating degree is $2^r-1$. This one comparison also occurs in
ordinary split filtrations by assigning each point's coordinates as the
weights of a common basis.

**Making the level requirement strict.** Now also allow each
complementary coordinate score $2-f_j$, where $f_j$ is coordinate
$j$. These $2r$ primitive tests still have just three levels. With
$c_j^+,c_j^-$ the counts for the two signs, the same inequalities hold
for $c_j=c_j^+-c_j^-$. All these differences must be positive, and
the length is at least their sum. Thus the first separating degree
remains $2^r-1$.

The positive-coordinate witness for $x_0$ also exposes every $x_i$
over $C$, so $C$ is closed. Each $x_{i-1}$ is the midpoint of $a_i$
and $x_i$, so their pair generates it for all these affine scores.
The two coordinate signs prevent either endpoint alone from generating
the midpoint. These are now rooted circuits. Adding any $x_i$ to $C$
generates $x_0$ by successive midpoints, so $C$ is a copoint avoiding
$x_0$.

In any single-channel realization of this latter closure where degree
one suffices, some primitive $f$ must expose $x_0$ over $C$. Applying
(1) successively forces

$$
\max_C f<f(x_0)<f(x_1)<\cdots<f(x_r).
$$

At least $r+2$ levels on one primitive test are therefore necessary.
This is an unbounded gap between the two requirements. The complementary
coordinates matter for this last argument. With the original $r$
coordinates alone, each $x_i$ dominates $x_{i-1}$.

## 5. When tests cannot be concatenated across channels

Now let each channel permit its own concatenations. Read out the maximum
separately for every test in every channel. If $\gamma_i$ is the closure
of channel $i$, the combined closure is

$$
 \gamma(A)=\bigcap_i\gamma_i(A).
$$

An alternative hiding the candidate in one channel need not do so in
another. For instance, on $X=\{(0,0),(1,0),(0,1),(1,1)\}$, give each
coordinate its own channel. The pair $(1,0),(0,1)$ then has the same
observations as the singleton $(1,1)$. Allowing the two coordinate
tests in one word distinguishes them at once.

**Exact number of binary channels.** Let $\gamma$ be *any* closure on
finite nonempty $X$ with $\gamma(\varnothing)=\varnothing$. The least
number of separately read channels with binary primitive tests realizing
$\gamma$ is the smallest number of colors on its copoints such that
**every union of copoints of one color is closed**. Here every
subcollection of a color must pass the union test. A copoint is a set,
counted once even if maximal for several omitted points.

*Necessity.* Each $\gamma_i$ contains $\gamma$ pointwise, hence each
$\gamma_i$-closed set is $\gamma$-closed. Given a copoint $C$ maximal
avoiding $z$, some $\gamma_i(C)$ must omit $z$. This is a closed
superset of $C$, so equals $C$. Assign that channel's color to $C$.
By Section 1, channel-closed sets are downsets of a preorder and are
closed under arbitrary unions. Thus every required union is closed.

*Sufficiency.* For each copoint $C$ use the binary indicator of
$X\setminus C$ in its assigned channel. For a candidate $x$, a reference
$a$ dominates $x$ there precisely if $a$ lies outside the union of
that channel's copoints omitting $x$. This union is closed by hypothesis
and omits $x$. Thus the channel can exclude $x$ only when $A$ lies in
a closed set omitting $x$. Conversely if $x\notin\gamma(A)$, extend
$\gamma(A)$ to a copoint avoiding $x$. Its test excludes $x$. This
proves the formula. Giving every copoint a separate color proves the
stated universality. ∎

Equivalently, make each collection of copoints with nonclosed union
a forbidden monochromatic set. This is a finite hypergraph coloring
problem. The criterion applies to binary primitive tests. For scores
with more levels, channel-closed sets can fail to be union closed.

**Arbitrary additive scores.** There is a corresponding finite covering
criterion. Consider all closures $\delta$ on $X$ satisfying both
conditions below.

1. Every $\delta$-closed set is $\gamma$-closed.
2. There is a partition of $X$ into classes and a convex geometry on
   these classes such that $\delta(A)$ is the union of the classes in
   the closure of the classes met by $A$.

The minimum channel count is the smallest number of such closures whose
closed sets together include every copoint of $\gamma$. Indeed, each
actual channel gives such a partition by its profile ties, by Section 1.
The same maximality argument forces each copoint to be covered. In the
other direction, each chosen closure is realizable by Section 3 on the
classes, repeating the class scores on its members. Condition 1 ensures
that no channel can exclude an intended dependency. A covered copoint
excludes every intended nondependency that it witnesses. This gives
the exact closure by intersection. Different channels can use different
partitions.

## 6. A sharp count from integer lattices

Let $M=p_1\cdots p_r$ be squarefree with $r\ge1$, and take all lattices
$a\mathbb Z$ with $a\mid M$, labelled by $a$. For nonempty $A$ the
tensor sum in degree $n$ is $\gcd(A)^n\mathbb Z$, so

$$
 \gamma(A)=\{b\in X:\gcd(A)\text{ divides }b\}.
$$

Here the label $b$ ranges over positive divisors of $M$. The
[prime-by-prime scores](ARITHMETIC.md) give $r$ binary channels, one
per prime, with primitive score $-v_{p_i}(a)$ in $\{-1,0\}$.

**Even with arbitrary additive scores, at least $r$ channels are
necessary.** Let $D_i=\{a:p_i\mid a\}$ within this divisor set.
It is the closure of $\{p_i\}$ and maximal closed avoiding $1$.
As in Section 5, each $D_i$ must be closed in at least one channel.

Suppose some channel with closure $\delta$ makes both $D_i,D_j$ closed,
where $i\ne j$. Then $\delta(\{p_j\})=D_j$, since $\delta$ contains
$\gamma$ and $D_j$ is closed in the channel. Both $1$ and $p_i$ lie
outside it. Adjoining either to $\{p_j\}$ generates all of $X$ already
under $\gamma$, so also under $\delta$. By Section 1 the profiles of
$1$ and $p_i$ must coincide **in this channel**. But $D_i$ contains
$p_i$ and omits $1$, impossible for a channel-closed set containing
one of two identical profiles. Therefore the $D_i$ require distinct
channels. This uses no assumption that a channel distinguishes all
points.

The example separates two questions. The local scores in each channel
can have uniquely recoverable maximal profiles, while the global data
forget which profiles belonged to the same original generator.
