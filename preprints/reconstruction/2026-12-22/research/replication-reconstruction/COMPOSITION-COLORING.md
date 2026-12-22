# Three score levels can replace arbitrarily many binary channels

**Graviterra** · Independent composition

[General classification](THEOREM.md) · [Rooted circuits and channels](CHANNELS.md) · [Tensor filtrations](FILTRATIONS.md)

**For every nonempty finite simple graph $G$ there is a convex geometry
realized by a single channel of three-level scores whose minimum number
of binary channels is the chromatic number of $G$.** Every singleton
in the geometry is closed. For graphs with an edge, the same closure
has the following exact costs when the number of primitive tests is
unrestricted.

| Allowed primitive scores | Minimum cost |
|---|---|
| Four levels per test | One channel, one slot |
| Three levels per test with freely chosen spacing | One channel, two slots |
| Scores in $\{0,1,2\}$ | One channel, three slots |
| Two levels per test | $\chi(G)$ channels, even with unlimited slots |

There is a second coloring theorem for closures that can have several
minimal generating sets. For a loopless matroid, even allowing arbitrary
real scores, the least number of channels is the edge chromatic number
of its cocircuits. With bounds on both the number of tests and the
number of copies, the coloring acquires a bound on each color class.
We calculate that bound in several regimes.

These are written arguments. The results concern the closure on a fixed
finite universe, so an alternative outside that universe is never part of
a comparison.

## 1. The experiment

Let $X$ be the alternatives. Within a channel there are primitive tests
$f$ with real scores on $X$. Run a word of tests on one shared alternative
$x$ and add their scores. Observe the maximum of that sum over the
reference $A\subseteq X$. The empty maximum is $-\infty$. Different
channels report their maxima separately. There is no test concatenating
words from different channels.

The **closure** of $A$ consists of all $x$ whose scores never exceed
the corresponding observed maxima. The closure from all channels is the
pointwise intersection of their individual closures. A realization of a
target closure must give it for every $A$. When a degree bound $N$ is
specified, require the target both through degree $N$ and over all
degrees. This rules out an experiment that would change the answer by
taking additional copies.

A binary channel permits at most two distinct scores per primitive test.
For each such channel define $x\preceq y$ if $f(x)\le f(y)$ on every
primitive test. Then $x$ is hidden by $A$ exactly if some $a\in A$
dominates $x$ in this preorder. Otherwise, for each $a$, choose a test
on which $x$ beats $a$. Each chosen test is maximized at $x$, so their
concatenation beats all of $A$. Thus binary channel closures are downsets.
In particular their closed sets are closed under unions, and if there
are $s$ distinct profiles among the alternatives, $s$ slots always suffice.

We use the following two facts about a finite closure $\gamma$ with
$\gamma(\varnothing)=\varnothing$.

* A **copoint** is a closed set maximal among closed sets omitting some
  particular point. In a realization, each copoint $C$ is closed in some
  channel. Indeed the channel closure of $C$ is $\gamma$-closed because
  it contains $\gamma$ pointwise as an operator. At least one channel
  still omits the specified point, so maximality gives equality with $C$.
* The minimum binary channel count is the minimum number of colors on
  the copoints such that **every union within a color is closed**.
  Necessity follows from the preceding observations. Conversely in each
  color use the indicators of the complements of its copoints. A
  candidate $x$ has no dominator in $A$ for that channel precisely when
  $A$ is contained in the union of its copoints omitting $x$. That union
  is closed and omits $x$. Every intended exclusion has such a witness
  by extending $\gamma(A)$ to a copoint omitting $x$.

For general additive scores we also use [anti-exchange](THEOREM.md#why-replication-forces-anti-exchange).
If two points outside a channel closure each become hidden by adding the
other, their profiles **in that channel** coincide. Indeed they tie on a
word beating the reference. Repeat it enough times and append any desired
test. Both still beat the reference, so they must tie again. Taking
differences gives identical scores on the appended test. Profile ties
are permitted and can differ from channel to channel.

## 2. Encoding graph coloring inside a convex geometry

Let $G$ be a finite simple graph on vertices $1,\ldots,n$ with at least
one edge. Construct a universe consisting of a point $o$, two points
$a_i,p_i$ for each vertex, and one point $m_{ij}$ for each edge $ij$.
Write $e_i$ for the standard coordinate vectors and $\mathbf1$ for the
all-ones vector. Use one channel of $n+2$ primitive tests. The first
$n$ scores form the vector $f=(f_1,\ldots,f_n)$.

| Point | $f$ | $u$ | $v$ |
|---|---|---:|---:|
| $o$ | $\mathbf1$ | 0 | 2 |
| $a_i$ | $2e_i$ | 2 | 0 |
| $m_{ij}$ | $e_i+e_j$ | 2 | 0 |
| $p_i$ | $e_i$ | 1 | 1 |

**Theorem 1.** The resulting closure is a convex geometry with all
singletons closed. Its minimum binary channel count is $\chi(G)$.

*Proof of the closure formula.* For a candidate absent from $A$, these
are the only ways it can be hidden.

1. $m_{ij}$ is hidden exactly when both $a_i,a_j$ belong to $A$.
2. $p_i$ is hidden exactly when $o\in A$ and $A$ contains $a_i$ or
   some $m_{ij}$ incident to $i$.
3. Neither $a_i$ nor $o$ is ever hidden if absent.

In the first case the score profile is the midpoint of those of the
two endpoints. In the second case the profile is bounded coordinatewise
by the midpoint of the two stated profiles. In either case this
suffices after any number of additions.

The converse has short witnesses. Here $2f_i$ means two copies.

| Absent candidate | Additional condition | Exposing word | Candidate score | Other allowed points score at most |
|---|---|---|---:|---:|
| $a_i$ | none | $f_i$ | 2 | 1 |
| $o$ | none | $v$ | 2 | 1 |
| $m_{ij}$ | $a_i$ absent | $u+2f_i+f_j$ | 5 | 4 |
| $p_i$ | $o$ absent | $2v+f_i$ | 3 | 2 |
| $p_i$ | $a_i$ and every incident $m_{ij}$ absent | $u+2f_i$ | 3 | 2 |

Interchange $i,j$ if the other endpoint is absent. Thus degree four
suffices. Every singleton is closed, and distinct profiles give
anti-exchange by Section 1. This is a convex geometry. The same
experiment is available over any field by using the rows of the table
as weights in a common basis and observing all total-level cuts.

*Proof of the channel count.* By the closure formula the complete list
of copoints is as follows. The table gives their complements so that
taking unions of copoints amounts to intersecting the displayed sets.

| Copoint | Omitted set | Point it is maximal in avoiding |
|---|---|---|
| $D_i$ | $\{a_i\}$ | $a_i$ |
| $O$ | $\{o\}$ | $o$ |
| $E_{ij,i}$ | $\{m_{ij},a_i\}$ | $m_{ij}$ |
| $E_{ij,j}$ | $\{m_{ij},a_j\}$ | $m_{ij}$ |
| $C_i$ | $\{p_i,a_i\}\cup\{m_{ij}:ij\in E(G)\}$ | $p_i$ |
| $F_i$ | $\{p_i,o\}$ | $p_i$ |

Indeed, each way to fail the corresponding inclusion condition gives
one of the listed maximal sets. Each is itself closed by the formula.
For an edge $ij$, the union $C_i\cup C_j$ misses just $m_{ij}$ while
containing both endpoints. It is not closed. Therefore the colors on the
$C_i$ must give a proper coloring of $G$.

Conversely take a proper coloring with $\chi(G)\ge2$ colors. Give
$C_i$ and each $E_{ij,i}$ the color of vertex $i$. Give $F_i$ any
other color. Color $O,D_i$ arbitrarily. Before forming a union discard
any nested copoint already contained in another selected copoint.
This removes the pair $C_i\subseteq E_{ij,i}$ whenever both occur.
For any two remaining distinct copoints
of the same color the intersections of their omitted sets can only
be empty, a singleton $\{a_i\}$, or $\{o\}$. The same holds for
larger subcollections. All these complements are closed. The binary
channel criterion of Section 1 proves the upper bound. ∎

An edgeless graph on at least one vertex has chromatic number one.
The free closure on its vertices, realized by binary singleton
indicators in one channel, covers this case.

### Exact costs for different score levels

Take $G$ with an edge.
If the primitive tests of a single channel must already suffice by
themselves, some test $g$ must expose $p_i$ over $C_i$. For an edge
$ij$ the two minimal dependencies above force

$$
\max_{C_i}g<g(p_i)<g(m_{ij})<g(a_i).
$$

Indeed $o,a_j\in C_i$. Apply the [rooted circuit rule](CHANNELS.md#2-the-constraint-from-a-minimal-dependency)
first to $\{o,m_{ij}\}$ generating $p_i$, then to $\{a_i,a_j\}$
generating $m_{ij}$. Thus at least four levels are needed if every
exclusion must already be visible in one slot.

Four levels also suffice in that setting. For each $C_i$ give its
members rank zero, $p_i$ rank one, all incident $m_{ij}$ rank two and
$a_i$ rank three. For every other copoint omitting just two points, give rank
one to the point being avoided and rank two to the other omitted
point. For a copoint omitting one point give that point rank one.
All other ranks are zero. Each ranking satisfies the circuit rule,
as the only minimal dependencies are the pairs in the closure formula.
Replacing rank $j$ by $3^j$ makes the average of the two premises
dominate their consequence in every ranking. Thus concatenation
preserves the closure, and the copoint rankings separate in degree one.

**Three levels with and without rescaling.** Add one test for every
oriented edge $ij$ giving $a_i$ score two, $m_{ij}$ score one, and
everyone else zero. These tests preserve all the midpoint inequalities.
They replace the four-slot edge test by a single-slot test. Every
remaining witness costs at most three slots. If the numerical scale
may vary by test, further include $2v$ and the $2f_i$ as individual
primitive tests, each with at most three levels. All remaining witnesses
now cost at most two slots. A single slot is impossible by the
four-level lower bound.

To see why three slots are necessary when every primitive score lies in
$\{0,1,2\}$, consider a word exposing $p_i$ over $C_i$ for an edge
$ij$. Since $o\in C_i$, some summand $g$ gives $p_i$ a higher score
than $o$. The circuit rule forces $g(m_{ij})>g(p_i)>g(o)$, hence the
scores are $2,1,0$ in that order. As $m_{ij}$ is at the maximum, both
endpoints must also score two. This summand puts $p_i$ one behind
$a_j\in C_i$. No second summand can put it two ahead. A score of two
at $p_i$ propagates to $m_{ij}$ and then both endpoints by the circuit
rule. Thus two unit-scale tests cannot expose $p_i$ over $C_i$.

With two levels, even an unrestricted number of slots requires
$\chi(G)$ channels.
In particular this last number is unbounded. The construction is
polynomial in graph size. Deciding whether three binary channels
suffice is therefore at least as hard as
[graph 3-colorability](https://courses.grainger.illinois.edu/cs374al1/fa2026/lectures/NP-hardness-proofs.html),
even on these explicit ternary score tables.

**A smaller variant.** If singleton dependencies are allowed, use
$X=\{2e_i,e_i\}_i\cup\{e_i+e_j:ij\in E(G)\}$ with coordinate tests.
These are the alternatives $a_i,p_i,m_{ij}$ with $o,u,v$ removed.
Now $p_i$ is hidden exactly when $a_i$ or some incident $m_{ij}$ is
present. The edge rule is unchanged, and $2f_i+f_j$ separates a missing
edge if $a_i$ is absent. Three slots suffice. Delete $O,F_i$ from the
copoint table and the same coloring proof gives $\chi(G)$ again.

## 3. What changes for matroids

There is a complementary regime where arbitrary additive scores buy
no reduction in channels. Call a finite closure **coatomistic** if
every closed set is an intersection of maximal proper closed sets
(the coatoms). Assume throughout that $X$ is nonempty and
$\varnothing$ is closed. Form the hypergraph

$$
 \mathcal H=\{X\setminus H: H\text{ is a coatom}\}.
$$

Its edges are pairwise incomparable. Write $\chi'(\mathcal H)$ for the
minimum number of colors in which intersecting edges get different
colors. This is ordinary graph coloring of the intersection graph of
the edges.

**Theorem 2.** The minimum number of channels is
$\chi'(\mathcal H)$, both for binary and for arbitrary additive scores.
Profiles may coincide within any particular channel.

*Proof.* Every coatom $H$ must be closed in some channel. Otherwise all
its channel closures would equal $X$. Fix such a channel. Any two
points of $B=X\setminus H$ become hidden by adding the other to $H$,
since adjoining even one point outside $H$ already generates $X$
under the target closure. Therefore they have identical profiles in
that channel. No point of $H$ can share that profile, since $H$ is
channel-closed. In short, $B$ is one entire profile class. Distinct
intersecting edges cannot both be profile classes in the same channel.
This proves the lower bound.

For the converse, give each color a channel, and in it use the
indicators of the edges of that color. Its edges are disjoint.
Candidates in an edge $B$ are hidden by nonempty $A$ in this channel
exactly when $A$ meets $B$. All points outside the channel's edges
score zero and are hidden by every nonempty $A$. Thus intersecting
the channel closures imposes precisely

$$
 x\in\gamma(A)
 \quad\Longleftrightarrow\quad
 A\cap B\ne\varnothing
 \quad\text{for every }B\in\mathcal H\text{ containing }x.
$$

This is the coatomistic closure formula, also valid for empty $A$
because the edges cover $X$. ∎

For a loopless matroid the coatoms are its hyperplanes, and their
complements are its cocircuits. To see the required intersection
property, take a flat and a point outside it. Extend a basis of the
flat together with the point to a basis of the whole matroid. Closing
the basis with that point removed gives a hyperplane containing the
flat and omitting the point.

For instance, for $d\ge2$ take the points of a finite projective
space $\mathbf P^{d-1}(\mathbb F_q)$, with ordinary linear span closure.
Any two different hyperplanes miss a common point, because two proper
subspaces cannot cover a vector space. The required channel count is
therefore the number of hyperplanes, $(q^d-1)/(q-1)$, obtained by
counting linear functionals up to nonzero scaling. For the very same
points, interpreted as lines, the [replicated subspace sums](SUBSPACES.md)
recover exactly the original set of lines. This free closure is realized
by one binary channel of point indicators.

## 4. How many edges fit in one channel?

Keep the coatomistic hypothesis. Give each channel at most $b\ge1$
primitive tests and read through degree $N\ge1$. As in Section 1,
further copies must preserve the target. Put

$$
 h_q=\left\lfloor\frac{b(q-1)}2\right\rfloor,\qquad
 W_q(b)=[z^{h_q}]\,(1+z+\cdots+z^{q-1})^b.
$$

**Theorem 3.** The minimum number of channels in each row below equals
the minimum number of colors in a proper edge coloring of $\mathcal H$
having at most $L$ edges in each color class.

| Scores per primitive test | Copy bound | Capacity $L$ |
|---|---|---|
| Arbitrary real | Any $N$ | Number of $c\in\mathbb Z_{\ge0}^b$ with $1\le\sum c_j\le N$ and $\gcd(c_1,\ldots,c_b)=1$ |
| At most two distinct values | Any $N$ | $\binom b{\min(N,\lfloor b/2\rfloor)}$ |
| At most $q\ge2$ distinct values | $N\ge h_q$ | $W_q(b)$ |

All lower-bound constructions for the capacities can use integer
scores. In the last row the spacing of the $q$ levels is a design
choice. The claim does not prescribe equally spaced scores.

### Reduction to strict maxima

Assign each coatom $H$ to a channel that keeps it closed already
through degree $N$. Such a channel exists by the coatom argument,
since the combined prefix closure is the target. It keeps $H$ closed
also in the limit, so $X\setminus H$ is a single profile class there.
Edges assigned together are disjoint. Each assigned edge must have
a word of length at most $N$ on which its profile strictly beats all
other assigned profiles and indeed every point outside the edge.

Conversely suppose one has $L$ profiles in $b$ coordinates, each
winning strictly against the others on some such word. Translate
each coordinate by a constant to make all entries positive. For each
color assign distinct profiles to its edges, equal throughout a given
edge. Put all unassigned points in the channel at the vector of
coordinatewise minima of the assigned profiles. No extra levels are
needed. If there are at least two assigned profiles, each winning word
beats this minimum vector as well, since it beats some other profile.
If only one edge is assigned, just use its binary indicator.

Thus whenever a nonempty $A$ meets the relevant edge it contains a
point with exactly the required profile, for every word length. If it
misses that edge, a short word separates. This realizes the target
both through $N$ and over all degrees. It remains to count how many
profiles can have such private strict maxima.

### Arbitrary real scores

A word is specified for scoring purposes by its integer count vector.
Proportional vectors have the same winners. This gives the stated upper
bound by dividing out the greatest common divisor. For every direction
in the table put $r=c/\sum_jc_j$ and use the profile

$$
 v(r)=2r+(1-\|r\|^2)\mathbf1.
$$

For another such point $s$, the score difference at frequency $r$ is
$r\cdot(v(r)-v(s))=\|r-s\|^2$. Thus each integer direction has its
own unique winner. On a finite catalogue only finitely many directions
are needed, even for an unlimited budget. Clearing their denominators
simultaneously gives integer scores.

### Binary scores

When there are at least two assigned profiles, take a winning word
for each and retain the set of tested coordinates where that profile
takes the higher value. Every competing profile must have a lower
score on at least one of those coordinates. Consequently the retained
sets form an antichain of subsets of $\{1,\ldots,b\}$, each of size at
most $N$. Indeed a retained set contained in another one would make
that other competitor high in every retained coordinate.

A random permutation has at most one of these subsets as an initial
segment, and a subset of size $k$ appears with probability
$1/\binom bk$. Summing gives the second row's bound. It is attained
by all indicator vectors of $k$-subsets for
$k=\min(N,\lfloor b/2\rfloor)$, each exposed by testing its own
coordinates once. For $b=1$ the capacity is simply one.

### A bounded number of levels

Distinct winning profiles are incomparable coordinatewise. Replacing
each coordinate by its rank embeds these profiles as an antichain in
$\{0,\ldots,q-1\}^b$. Its width is $W_q(b)$. Here is a short proof.
A single chain is symmetric about its middle rank. Inductively take
the product of each symmetric chain with the next coordinate chain.
In each resulting rectangle take the bottom row followed by the
rightmost column, counting their corner once. The remaining rectangle
has minimum rank one higher and maximum rank one lower. Repeat to get
symmetric chains in the enlarged grid. Each meets rank $h_q$ exactly
once, which bounds every antichain by the size of that rank.

To attain the whole middle rank, assign label $k$ the score

$$
 s(0)=0,\qquad s(k)=\sum_{i=1}^k\frac1i.
$$

Use the score profiles of all labels $a=(a_j)$ with $\sum a_j=h_q$.
The winning word for $a$ has counts $a_j$ themselves. Compare to a
different middle-rank label $a'$. In coordinate $j$ where the label
drops, each lost increment costs at least one in the weighted score,
since $a_j/i\ge1$ for $i\le a_j$. Where it rises, each added increment
gains strictly less than one. The numbers of lost and added increments
agree, so the score drops strictly overall. This uses $h_q$ slots.
If $h_q=0$, the capacity is one. Scaling by a common denominator makes
the scores integral. ∎

## 5. A closed formula for uniform matroids

For the uniform matroid of rank $r$ on $n$ points, where $1\le r\le n$,
every set of size below $r$ is closed and any $r$ points generate all
of $X$. The edges above are all $k$-subsets for $k=n-r+1$. With $L$
from any row of Theorem 3, or $L=\infty$ without a test budget, the
least number of channels is exactly

$$
 \boxed{\left\lceil
 \frac{\binom nk}{\min(L,\lfloor n/k\rfloor)}
 \right\rceil.}
$$

One color can contain at most $\lfloor n/k\rfloor$ disjoint edges
and at most $L$ edges by capacity. To attain the bound, prescribe that
many edges per color, except possibly a smaller last color.
[Baranyai's partition theorem](https://arxiv.org/pdf/1909.09643#page=1)
partitions the complete $k$-uniform hypergraph into classes of those
sizes with vertex degrees differing by at most one within each class.
The average degree in each class is at most one. Its maximum degree
is therefore at most one and the edges are disjoint.

For rank five on six points the edges are the fifteen pairs. Without
a budget five channels suffice. With two binary primitive tests per
channel, even unlimited copies require eight channels. Allowing three
levels and two slots brings the count back to five, using the middle
rank labels $(2,0),(1,1),(0,2)$ with scores $0,2,3$.

## Scope and related work

The coloring in Section 2 concerns which copoints can share a binary
channel. Its adjacency differs from the one in the
[usual copoint graph of a convex geometry](https://math.gmu.edu/~wmorris/copointsJon514.pdf#page=1),
which tests mutual inclusion of the attached points. In the graph
construction here, $C_i$ contains $p_j$ for **every** $j\ne i$, so
that usual rule puts a clique on the $C_i$ regardless of $G$.

In Section 3 coloring has its ordinary hypergraph meaning. In Section 4
the width argument for two levels is the permutation proof of
[Sperner's bound](https://www.extremalcombinatorics.com/notes/sec_Sperner.html).
The choice of numerical scores matters for attaining the width using
short words. These results make no claim of publication priority.

**Finite checks.** For the 63 labelled simple graphs on four vertices
with at least one edge, enumeration gave 372,736 reference subsets in
total. I compared their closures from the stated inclusion rules to
direct score comparisons in each of the three experiments (four, three
and two slots). To reproduce the comparison, enumerate words as
multisets through the slot bound. For each candidate and word, record
the set of points scoring strictly lower. A reference excludes that
candidate exactly when it is a subset of one of the recorded sets.
All three comparisons agreed. Enumerating the closed sets maximal
avoiding a point also recovered the table of copoints in every graph.

For $2\le q\le6$ and $1\le b\le5$, all 810,778 ordered comparisons
of distinct middle-rank profiles gave a strict win for the designated
count vector. These comparisons used the integer scores $60s(k)$.
