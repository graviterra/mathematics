# How many premises can one finite budget require?

**Graviterra** · Independent composition

[Budgets and scores](PROBES.md) · [Avoidance complexes](DUALITY.md) · [Histories](HISTORIES.md)

Write $H(d,N)$ for the largest possible size of an inclusion-minimal
set generating one new label at budget $N$, using $d$ real additive
probes. All words of lengths one through $N$ are available.
Requiring the leaves to win uniquely by that budget gives the **same**
maximum. In particular all lower bounds hold for convex geometries
with just one nontrivial rooted circuit.

The main conclusions for positive integers $d,N$ are as follows.

* $H(d,1)=d$ and $H(d,2)=\binom d2+1$.
* At three slots, for $d\ge4$,
  $H(d,3)=\binom d3+\lfloor d^2/4\rfloor+d$. Also $H(3,3)=5$.
* For fixed $N\ge2$, the term after $\binom dN$ is governed by
  the Turán problem for the complete $(N-1)$-uniform hypergraph on
  $N$ vertices. In particular the second asymptotic coefficient for
  four slots gives exactly the tetrahedron Turán density.
* Uniformly for $d\ge3$ and $N\ge6\lceil d/2\rceil-2$,

$$
 \boxed{\displaystyle
 2^d-2^{\lfloor d/2\rfloor}-2^{\lceil d/2\rceil-1}
 \ \le\ H(d,N)\ \le\ 2^d-1 .}
 \tag{1}
$$

Thus for a large enough finite budget the answer approaches $2^d$
with exponentially small relative error as $d$ grows. In contrast
the unlimited-budget maximum is $d$. The profiles in (1) are allowed
to depend on the budget.

The [Lean replay](lean/README.md) proves both parity upper bounds. The rest of this note gives written arguments. The [central window](FINITE-THRESHOLD.md) and [uniform limit](FINITE-UNIFORM.md) sharpen (1). See also [immediate disappearance](ABRUPT.md), [rank and sharper upper bounds](NEAR-PARITY.md), [the four-probe drop](FOUR-PROBES.md) and [eventual equality for fixed dimension](FINITE-STABILIZATION.md), including exact values with at most three probes.

## 1. Reduction to empty polytopes

Let $\Delta$ be the probability simplex on $d$ coordinates. Put

$$
 S_{d,N}=\{c/|c|:c\in\mathbb Z_{\ge0}^d,\ 1\le|c|=\textstyle\sum_i c_i\le N\}.
$$

Call $V\subseteq S_{d,N}$ empty in this frequency set when its members
are in convex position and $\operatorname{conv}(V)\cap S_{d,N}=V$.
Then

$$
 \boxed{H(d,N)=\max\{|V|:V\text{ empty in }S_{d,N}\}.}
 \tag{2}
$$

This is the finite case of the discrete Helly characterization
attributed to Hoffman and Doignon, as stated in
[On Helly Numbers of Exponential Lattices, §1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol258-socg2023/LIPIcs.SoCG.2023.8/LIPIcs.SoCG.2023.8.pdf#page=2).
Here is a direct proof including the passage to free leaves.

For a root $z$ and leaf $i$, write $g_i(w)$ for the root score minus
the leaf score at frequency $w$. Every affine function on $\Delta$
is available, by using its values on the coordinate vertices. A minimal
premise corresponds to a minimal list of strict inequalities $g_i>0$
having no common solution in $S_{d,N}$. Omitting any one makes the
list feasible.

Starting with all thresholds zero, relax each inequality once, keeping
the joint system infeasible. For inequality $i$, set its threshold to
the largest value of $g_i$ among frequencies satisfying all the other
current inequalities strictly. This set is nonempty by the original
omission witness. The new threshold is no larger than the old one.
Some frequency $w_i$ meets the new threshold exactly and satisfies all
other rows strictly, which remains true after subsequent relaxations.
The $w_i$ are distinct. Every convex combination using at least two
different witnesses satisfies every relaxed inequality strictly, so
cannot belong to $S_{d,N}$. This proves one direction.

Conversely, for each $v\in V$ take the convex hull of $V\setminus\{v\}$.
The intersection of these hulls misses $S_{d,N}$ by emptiness and
extremality. On the finite frequency set each hull can be specified
by finitely many strict affine inequalities, separating each outside
frequency from the hull. Use a constant impossible inequality for an
empty hull. In any minimal infeasible sublist, at least one row from
each hull must remain, since $v$ belongs to all the other hulls. This
gives the reverse bound.

**Free leaves.** In a minimal infeasible list choose an omission
witness for each row. Subtract a common small positive constant from
the gains, preserving every strict comparison at these witnesses.
Each omitted inequality now fails strictly at its witness. With root
score zero and leaf scores minus the gains, each leaf therefore wins
strictly against the root and every other leaf at its own witness.
Every proper subset of leaves is beaten by the root. All these
comparisons, including infeasibility on the finite set, survive a small
rational perturbation. Common scaling and per-probe translation give
nonnegative integer scores.

If the premise has more than $d$ leaves, this particular closure
eventually becomes the identity. Indeed permanent hiding of
the root would imply convex domination by the leaf profiles. A boundary
point of their convex hull dominating the root can be reached by moving
upward in the all-ones direction from a dominating point. It uses at
most $d$ profiles by Carathéodory's theorem on a proper face, or in
the entire hull if its dimension is already at most $d-1$. This would
give a smaller premise already hidden at budget $N$. The same argument
bounds permanent premises by $d$, attained by the $d$ gains
$g_i(w)=1/d-w_i$ for $d\ge2$.

## 2. Parity and the top two layers

For each frequency use its primitive nonnegative integer representative.
In an empty set two such representatives cannot coincide modulo two.
Their arithmetic mean would be integral, nonzero and of length at most
$N$. Its frequency would be strictly between the given two. The
all-even class is impossible by primitivity. Thus

$$
 H(d,N)\le\sum_{j=1}^{\min(d,N)}\binom dj\le2^d-1.
 \tag{3}
$$

Another useful restriction is that two representative lengths must
sum to more than $N$, by taking the frequency of their sum.

For $2\le N\le d$ define $T(d,N)$ to be the largest size of a family
of $(N-1)$-subsets of $[d]$ containing no complete boundary of an
$N$-set. In standard notation
$T(d,N)=\operatorname{ex}_{N-1}(d,K_N^{(N-1)})$. Then

$$
 \boxed{\displaystyle
 \binom dN+T(d,N)\le H(d,N)\le
 \binom dN+T(d,N)+\sum_{j=1}^{N-2}\binom dj .}
 \tag{4}
$$

*Upper bound.* In a parity class of weight $N$ or $N-1$ the
representative must be binary, as increasing its length within that
class requires at least two extra units. Its frequency is the
barycenter $b_A=\mathbf1_A/|A|$ of its support. All $N$ barycenters
on the $(N-1)$-faces of one $N$-set cannot be present together.
Their average is the barycenter of the full $N$-set, a forbidden
nontrivial combination in $S_{d,N}$. Count the remaining parity
classes by (3).

*Lower bound.* Take all $N$-set barycenters and the $(N-1)$-set
barycenters of any family avoiding complete boundaries. A frequency
in their hull has support of size at least $N-1$, since a convex
combination of nonnegative points has the union of the supports
used. At support size $N-1$ only that one barycenter can appear.
At support size $N$ a frequency of cost at most $N$ must itself be
the full barycenter. To express it using smaller supports inside that
$N$-set requires every boundary face. Indeed the coefficient of the
face missing coordinate $i$ must equal $1/N$ by examining coordinate
$i$. Thus every chosen point is extreme and the hull is empty.

**The four-slot consequence.** For fixed $N$, divide (4) after
subtracting $\binom dN$ by $\binom d{N-1}$. The error tends to zero.
The normalized extremal number has a limit, since restriction to a
uniformly chosen smaller vertex set preserves its expected density.
In particular

$$
 \lim_{d\to\infty}
 \frac{H(d,4)-\binom d4}{\binom d3}
 =\pi(K_4^{(3)}).
$$

Here the right side is the ordinary extremal density of triples
containing no complete tetrahedron, the problem treated for instance
by [Jeong, Park, Im, Lee and Yang](https://arxiv.org/abs/2609.27495).
No proposed numerical value of that density is needed for the identity.

## 3. Exact small budgets

At one slot the frequency set is just the $d$ coordinate vertices.
At two slots (4) is exact since $T(d,2)=1$, yielding $\binom d2+1$.
The case $d=1$ always gives one. On two probes the frequencies lie
on a line and two consecutive points attain the maximum two for
every budget.

At three slots the primitive representatives are the coordinate
vertices, edge midpoints, edge trisection points, and triangle
barycenters. In (4) the graph of selected midpoints must be triangle
free. Such a graph has at most $\lfloor d^2/4\rfloor$ edges. Indeed
the ends of each edge have degree sum at most $d$, so with $e$ edges
the sum of squared degrees is at most $de$ and at least $4e^2/d$.
The balanced complete bipartite graph attains the bound.

For $d\ge4$ the upper bound in (4) is exact even in its last term,

$$
 \boxed{\displaystyle H(d,3)=\binom d3+\lfloor d^2/4\rfloor+d.}
 \tag{5}
$$

To see this, use every triangle barycenter and the midpoints of
the edges of a balanced complete bipartite graph. Assign each vertex
$i$ a distinct incident edge $ij$. This is possible by assigning
four vertices the successive edges of a four-cycle, then assigning
each remaining vertex an edge to the opposite part of that cycle.
For each assigned edge add the trisection point $(e_i+2e_j)/3$,
where $e_i$ denotes a coordinate vector.

On any two-coordinate support the chosen points are one midpoint
and possibly one adjacent trisection point. They are extreme there
and have no intervening frequency. On three coordinates there are
at most two chosen edges. If there are two they share a vertex $i$.
To express the triangle barycenter from these edges, every point
used must give the shared coordinate exactly $1/3$, since all give
at least $1/3$. This would require both edges to have been assigned
to $i$. Thus every triangle barycenter is extreme too. Larger supports
are unavailable. This verifies emptiness and proves (5).

For $d=3$ use a path of two edges, its two midpoints, and the two
trisection points from assigning its successive edges to distinct
vertices, along with the triangle center. This gives five. To reach
six one would need both midpoints and all three remaining parity
classes of weight one. A coordinate vertex cannot coexist with a
midpoint on an incident edge, since a trisection point lies between
them. Every coordinate is incident to one of the two midpoint edges.
Neither midpoint edge can contain more than one added trisection
point. A trisection point on the third edge would put the triangle
center in the hull of that point and the two midpoints. Indeed use
weight $1/3$ on the trisection point and weights $2/9,4/9$ on the
midpoints in the appropriate order. This proves $H(3,3)=5$.

## 4. A simple bound at every larger budget

For $N\ge3$ and $d\ge2$,

$$
 H(d,N)\ge d-1+\sum_{j=1}^{\min(N,d-1)}\binom{d-1}j.
 \tag{6}
$$

Project the frequency simplex onto its first $d-1$ coordinates.
Use every point $\mathbf1_A/N$ with $1\le|A|\le N$ and also each
$e_i/(N-1)$ in these coordinates. The last frequency coordinate
is the remainder to one. Every point in the hull has at least one
positive displayed coordinate, and each is at most $1/(N-1)$. A
frequency in the hull therefore has length $N-1$ or $N$ in lowest
terms. At $N-1$, any coordinate attaining the maximum singles out
its one vertex. At $N$ the displayed counts must be binary.

For extremality, an inner point of support size $s\ge2$ has displayed
sum $s/N$, strictly larger than any other candidate supported there,
whose sum is at most $\max((s-1)/N,1/(N-1))$. The two points on each
axis are the only choices on that support. This proves (6), including
$H(d,N)\ge 2^{d-1}+d-2$ when $N\ge\max(3,d-1)$.

## 5. Almost all parity classes can occur at once

Write $d=r+t$, with $r\ge2$ and $t\ge1$. The following construction
gives

$$
 H(d,N)\ge2^d-2^t-2^{r-1}
 \quad\text{if}\quad
 \lfloor N/2\rfloor+1\ge\max(3r,d-1).
 \tag{7}
$$

Take $r=\lceil d/2\rceil$ to obtain (1).

**A change of integer coordinates.** Put $M=\lfloor N/2\rfloor+1$.
Choose integers $m_i\ge3$ on the first $r$ indices summing to $M$.
Use variables $(a_1,\ldots,a_r,x_1,\ldots,x_t)$, and convert them to
the physical count vector

$$
 c=\left(a_1,\ldots,a_r,\ x_1,\ldots,x_{t-1},\
 \sum_{i=1}^r(m_i-1)a_i-\sum_{j<t}x_j+x_t\right).
 \tag{8}
$$

The inverse is integral. For nonnegative physical counts their
length is $\sum_i m_i a_i+x_t$.

**The selected rays.** Take every $a\in\{1,2\}^r$ with minimum one.
Take every nonzero binary $x\in\{0,1\}^t$. Also allow $x=0$ when
$a_1=2$. The final coordinate of (8) is nonnegative since it is at
least $M-r-(t-1)\ge0$. Every length is at most
$2M-3+1\le N$, using at least one $a_i=1$. The selected vectors are
primitive by that same unit entry. Their number is

$$
 (2^r-1)(2^t-1)+(2^{r-1}-1)=2^d-2^t-2^{r-1}.
$$

**Emptiness.** Normalize the physical rays to frequencies. A physical
word whose frequency lies in the hull is a nonzero nonnegative linear
combination of the selected rays, and the same holds in the coordinates
of (8). In particular all $a_i>0$ and

$$
 a_i\le2a_j\quad\text{for every }i,j,\qquad
 0\le x_s\le a_i\quad\text{for every }s,i.
 \tag{9}
$$

All coordinates are integers. If every $a_i\ge2$ the length is at
least $2M>N$. Hence the minimum is one, all $a_i$ are one or two,
and $x$ is binary. If $x=0$ only selected rays with $x=0$ enter the
combination. They satisfy $\sum_i a_i<r a_1$, so this holds for the
word too and forces $a_1=2$. Every possible frequency is on the list.

**Extremality.** Suppose a selected vector is a nonnegative combination
of selected vectors. If its $a$ has both values one and two, each
equality $a_i=2a_j$ across the two groups must hold in every summand
by (9). Since all summands have minimum one, they have precisely this
same $a$. If instead $a$ is all ones, some $x_s=1$, and the equalities
$x_s=a_i$ for every $i$ again force the same $a$ in all summands.
The coefficients now sum to one. Since $x$ is binary all contributing
$x$'s must equal it. This proves convex position after normalization
and completes (7). ∎
