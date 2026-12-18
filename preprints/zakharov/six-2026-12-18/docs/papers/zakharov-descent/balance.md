# A rational lift for any number of localized centers of size at most two

[Descent](README.md) · [The common construction](replacement.md) · [The triangle exclusions](exceptional.md)

**Theorem.** Let a rational projection with two further coordinates admit an algebraically admissible lift. Suppose the sites satisfy [the localization hypothesis](replacement.md#the-projected-geometry). Each marked center is a positive rational mean of an affinely independent set of corners, and every comparison over multiple sites is localized to such a center and its specified corners. If each center carries at most two labels, there is a rational hollow lift with the same projection, the same multiplicities and two further coordinates. The sets of corners may overlap arbitrarily.

Every corner has at most four labels by the dimension-two bound. There is no assumption on which corner shapes agree, the number of centers, their denominators, or the rational ranks of their restrictions.

## Reduction to a quadrilateral

Apply the [capacity construction](replacement.md#one-common-choice-of-heights) with the same assignment at each corner in all its incident simplices. A center over only four-label corners is excluded by [the full-site theorem](full.md). If a corner has one or two labels, the construction already has capacity two. Otherwise each triple corner contributes its integer weight to the capacity on the first level, up to the required two. Thus a failure requires two labels at a center, one triple corner of weight one and all remaining corners full. The [interval test on each level](replacement.md#two-applications-of-the-interval-argument) excludes deficiency one on this support, and activity excludes higher deficiency. It suffices to exclude deficiency zero.

In the coordinates of the [signed height lattice](exceptional.md#the-lattice-and-its-sections), the weighted corner mean $M$ satisfies
$$
mM=T+K_1+\cdots+K_{m-1}.
$$
Here $T$ is a lattice triangle and the $K_i$ are lattice trapezoids, including parallelograms, counted with repetitions. Write $c,d$ for the two distinct integral center heights. Neither belongs to $M$. The polygon $Q=\operatorname{conv}(M\cup\{c,d\})$ has no interior lattice point. The boundary comparison tests of the preceding note apply.

Enclose $Q$ in a maximal lattice-free convex set. For existence take the closure of the union along any inclusion chain. No lattice point can be interior to that closure, since a small triangle surrounding the point could be approximated by three points of the union and hence in one member of the chain. Apply the maximal principle. By [Lovász's classification and the three triangle types, Theorem 1.2 and following paragraph](https://www.ams.jhu.edu/~abasu9/papers/polyhedrality_of_triangles.pdf#page=3), this full-dimensional set is a split, triangle or quadrilateral. The [width bound](exceptional.md#a-unit-direction) excludes the split. The preceding note excludes triangles of [type 3](exceptional.md#excluding-a-maximal-lattice-free-triangle-of-type-3), [type 1](exceptional.md#excluding-type-1-by-the-three-midpoints) and [type 2](exceptional.md#excluding-type-2-by-rounding-the-two-sides).

In the remaining case the four lattice contacts form a unimodular parallelogram. Take them in cyclic order as
$$
p_0=(0,0),\quad p_1=(1,0),\quad p_2=(1,1),\quad p_3=(0,1).
$$
Each is in the relative interior of its own side. The two centers are two of these contacts. The four outward normals have respective sign patterns $--,+-,++,-+$ with no zero components, since each contact strictly maximizes its own normal among these four points.

The polygon $M$ must extend beyond both ends of $[0,1]$ in both coordinates. For example, if $M$ lies in $x\ge0$, so does $Q$. The line $x=0$ and the original two supporting lines through $(1,0),(1,1)$ enclose a lattice-free triangle containing $Q$. Indeed its section at $x=1$ is $[0,1]$, and at $x>1$ the section is strictly inside that interval when nonempty. At $x=0$ the two contacts there are strictly inside the side. Each side of this triangle has an interior lattice contact, so it is maximal lattice-free. Enlarging beyond any side would make that contact interior. The other cases follow by reflections and exchanging axes.

## Replacing the four normals

At each $p_i$ choose a primitive integral outward normal $n_i$ of an **edge of $M$**, with the same open quadrant as above, such that
$$
h_M(n_i)\le n_i\cdot p_i,\qquad h_R(n)=\max_{z\in R} n\cdot z ,
$$
with strict inequality at both centers. These four inequalities need only hold on $M$.

To justify the choice, translate the contact to zero. The original side gives a normal in that quadrant with nonpositive support. At a center one can make this strict. If the support is zero, the maximizing face is disjoint from the origin, so perturb by a small multiple of a linear form strictly negative there. Finiteness of the vertices suffices. If the maximizing face is an edge, we are done. Otherwise take the cone of normals maximizing at this vertex and intersect it with the closed quadrant. Support is linear on this cone. Every nonzero axial ray has strictly positive support by the preceding extension property. Thus some extreme ray in the open quadrant has nonpositive support, strictly negative in the strict case. It is an edge normal of $M$. Choose its primitive representative.

Write $a_i,b_i>0$ for the absolute horizontal and vertical components of $n_i$ and $r_i=b_i/a_i$. A summand of $mM$ has an edge parallel to a primitive vector with absolute coordinates $(b_i,a_i)$, since the maximizing face of a sum is the sum of the maximizing faces.

## Balancing the top and bottom forces integral slopes

Put
$$
A=r_0+r_1,\qquad C=r_2+r_3,\qquad
x=\frac{C}{A+C},\qquad B=\frac{AC}{A+C}.
$$
Interchange the axes if necessary to ensure $B\ge1$. Indeed the value $B'$ for the interchanged axes satisfies
$$
\frac1{B'}=\frac{r_0 r_3}{r_0+r_3}+\frac{r_1 r_2}{r_1+r_2}
\le\frac{(r_0+r_1)(r_3+r_2)}{\sum_i r_i}=B.
$$
The inequality follows by writing $st/(s+t)=s-s^2/(s+t)$ and applying Cauchy–Schwarz.

Multiply the normals by positive weights $\lambda_i$ so that the absolute horizontal components of $N_i=\lambda_i n_i$ in order are $x,x,1-x,1-x$. The horizontal components cancel in each of the top and bottom pairs. The vertical totals are $B$ and $-B$. Thus $\sum N_i=0$. Define
$$
\mathcal C(R)=\sum_i h_R(N_i),\qquad
w(v)=\tfrac12\sum_i|N_i\cdot v|.
$$
The cost $\mathcal C$ is monotone, translation invariant and additive under Minkowski sums. For a segment of displacement $v$ its cost equals $w(v)$, the sum of the positive scalar products. Consequently
$$
w((u,0))=|u|,\qquad w((u,v))\ge B|v|.
$$
The second bound uses the top or bottom pair of scalar products. Every nonzero lattice vector therefore costs at least one and at least one of any independent pair costs at least $B$.

Write $\sigma$ for the sum of the two smallest weights. The integral polygon $mM$ saves at least one unit of support before weighting at each of the two centers. Since $\sum_i N_i\cdot p_i=1+B$,
$$
\mathcal C(mM)\le m(1+B)-\sigma. \tag{1}
$$

Every full polygon contains a lattice parallelogram of positive area, with one side parallel to any prescribed edge of the polygon. Indeed, translate a side joining the bases one primitive step along the bases toward their other endpoints. The resulting four points are in the trapezoid and form the required parallelogram. Either side joining the bases can be used. Thus each full polygon costs at least $1+B$, and $T$ costs at least $B$.

If $v$ is the primitive direction of any edge of a summand, then
$$
\mathcal C(mM)\ge (m-1)(1+B)+w(v).
$$
For an edge of $T$ use its segment. For an edge of a full polygon use the parallelogram with the given edge direction and a second segment of cost at least one, together with the bound $B$ for $T$. Combining with (1) gives
$$
w(v)+\sigma\le1+B. \tag{2}
$$
Apply this to the four primitive directions perpendicular to $n_i$. We obtain $Ba_i<1+B$. Since $B\ge1$, all $a_i=1$. In particular all $r_i$ are positive integers.

## Equality leaves only two points

Rotate the square by half a turn if necessary so that $A\ge C$, hence $x\le1/2$. We now have $\sigma=2x$. Apply (2) to the two bottom edge directions $(r_0,-1),(r_1,1)$. The scalar products against $N_3$ and $N_2$ respectively show
$$
(1-x)(r_0+r_3),\ (1-x)(r_1+r_2)\ \le\ 1+B-2x .
$$
Averaging gives
$$
\frac A2\le 1+\frac{AC}{A+C}-\frac{2C}{A+C},
\qquad (A-C)(A-2)\le0.
$$
As $A\ge C\ge2$, equality is necessary and $A=C$. Both original inequalities must be equalities, so $r_0+r_3=r_1+r_2$. Together with $A=C$ this gives $r_0=r_2$ and $r_1=r_3$.

Thus all weights are $1/2$ and the normals are opposite in pairs. Write $H=r_0+r_1=2B$. The cost of $T$ is now half the sum of its widths in the two coordinates
$$
U=u+r_0v,\qquad V=u-r_1v .
$$
By (1) with $\sigma=1$ and the lower bounds for the full polygons, $\mathcal C(T)\le B$. Hence the two widths sum to at most $H$. Since $U-V=Hv$, the integral $v$-coordinates of the triangle vertices span at most one unit. Noncollinearity forces a span of exactly one. For **every** pair of vertices on different levels, the difference in $U-V$ is then $H$ in absolute value. It can only be achieved by attaining both individual widths with opposite signs. Thus every upper vertex has the same $(U,V)$, namely $(\max U,\min V)$, and every lower vertex has $(\min U,\max V)$. The transformation is invertible. This leaves only two distinct vertices, a contradiction.

The quadrilateral is impossible, completing the exclusion of the double center. The construction therefore works at every center simultaneously. $\square$

## Scope

This gives an explicit replacement for the localized configurations, in any dimension, without a bound on the number of local conditions. The hypotheses concern the projected comparisons and the populations. General projections can have comparisons at several different means on one support, non-simplex sets of corners, or populated centers with more than two labels. The theorem alone does not settle stabilization.

## A deficit inequality with no localization assumption

Here is a consequence for **any** rational projection leaving two free coordinates in an admissible array. Write $n(v)$ for the number of labels over a site. If an occupied site $q$ is an average of other occupied sites with positive integral weights, then
$$
\boxed{\quad m q=\sum_i b_i v_i,\qquad m=\sum_i b_i
\quad\Longrightarrow\quad \sum_i b_i(4-n(v_i))\ge\min\{2,n(q)\}.\quad} \tag{3}
$$
The corners can be affinely dependent. Other comparisons, repeated centers and arbitrary denominators are allowed.

**Proof.** Combine equal sites by adding their weights first. Zero deficit contradicts [the full-site theorem](full.md). For deficit one and $n(q)\ge2$ keep two labels at $q$. There is just one triple corner of weight one and all others are full. Replace $v_i$ by formal simplex vertices $e_i$ and replace $q$ by $(b_i/m)_i$, retaining all the heights. This preserves admissibility. Indeed every old base row is a rational linear combination of the new ones, so on every restriction the old rational rows remain available. The new array is exactly the double-center pattern excluded above, by the interval argument in deficiency one and the polygon argument in deficiency zero. The pattern itself was excluded before constructing any new heights. This proves (3). $\square$

### Why the right side stops at two

Already in affine dimension three a center with three labels can have deficit exactly two. Use three barycentric coordinates of sum two and one height $t$. Take
$$
(2e_i,0)\quad(1\le i\le3),\qquad
(e_i+e_j,\pm1)\quad(1\le i<j\le3).
$$
This is the symmetric case of the [nine-label prism](https://arxiv.org/pdf/2612.26343#page=14). Here is a direct check. Any comparison has integral barycentric mean. A mean $2e_i$ forces a single label. At a mean $e_i+e_j$ only the two corresponding corners and the pair above the midpoint can occur. If a corner occurs, both occur and have equal positive mass. Thus the positive height is strictly between $-1$ and $1$. The signed corner totals are equal too, so the signed total on the midpoint pair is odd, making the signed height odd. This is impossible. The midpoint pair alone is hollow because a strict average of its two heights cannot be odd.

Now project onto $t$ alone. The three sites $-1,0,1$ each carry three labels. At $q=0$ with weights one on each extreme the deficit is $1+1=2$. Thus replacing $\min(2,n(q))$ by $n(q)$ in (3) would be false. This also exhibits an admissible lift for which the single fixed split of all triples in [the construction](replacement.md#one-common-choice-of-heights) has insufficient capacity at the center. Reversing the split on one triple gives capacities one and one, still short of three.

## Several simplices at the same center

A variant eliminates the uniqueness of a corner representation. Partition the sites into corners and centers, with each center carrying at most two labels. Suppose every projected comparison using several sites has mean a center $q$ and uses that center and only corners besides it. Call a corner heavy if it carries at least three labels. At each double center $q$ use the set $H_q$ of heavy corners that can occur with positive weight in some convex representation of $q$ by heavy corners alone. If it is empty there is no further condition. Otherwise let
$$
D_q=\min\{d>0:\ d\in\mathbb Z,\ d(q,1)\in\textstyle\sum_{v\in H_q}\mathbb Z(v,1)\}.
$$
This is well-defined by rational feasibility. Assume every vertex of the polytope of probability distributions on $H_q$ with mean $q$ has entries in $\frac1{D_q}\mathbb Z$. Then an admissible lift with two free coordinates implies a rational hollow lift with the same projection and populations.

**Proof.** Put all centers at first height zero. Put corners of size one or two entirely at first height one. Split triples and full corners as $1+2$ and $2+2$ respectively. At a corner use last height zero for a singleton in each level and zero and one for a pair. Every prospective mixed-site comparison must use the center and hence only first height zero. Its conditional distribution on corners represents $q$ using heavy corners. Thus an empty $H_q$ precludes the comparison and we can use last heights zero and one as needed there.

For a single center label use last height one. Every conditional distribution uses a triple by the full-site theorem. Its label has last height zero, so a positive mean cannot be signed integral. For two center labels let $D=D_q$. The total probability on triples in **every** conditional distribution is at least $2/D$. Indeed apply (3) to the vertices after clearing denominator $D$, omitting sites with zero weight, and take convex combinations. Use last heights $-1/D,1-1/D$ at the center. After adding $1/D$ to the last coordinate, the conditional corner mean lies in $[1/D,1-1/D]$, and the two center heights are zero and one. Every signed comparison over the same support has total corner coefficient divisible by $D$ by definition of the subgroup. Its shifted last height is integral, contradicting strict positivity. Single-site comparisons are already excluded by the two levels and the distinct last heights on each level. $\square$

For example take corners $\pm e_1,\pm e_2$ in the plane, each carrying three labels, and two labels at the origin. The only integral nonvertex of the diamond is the origin. A signed combination of corners alone has odd coordinate sum, so any mixed-site comparison uses the center. The two opposite pairs give the two extreme representations, with $D=2$ by parity. This gives one rational lift for both segments and for every mixture of them. No single simplex of corners covers all these representations.

## A different lift for triples by parity

The nine-label example gives a second construction, including centers too large for the binary construction. It uses no assumptions about an original lift.

**Theorem.** Suppose each site of a rational projection has at most three labels. Color each site black or white. Suppose that for every projected comparison using at least two sites

* at least one of the sites used is black, and
* the total signed coefficient of the black sites is even.

Then the projection has a rational hollow lift by two coordinates. The common means need not be occupied sites.

**Proof.** Use barycentric height vectors of sum two, dropping the redundant third coordinate. Give the white labels at each site distinct vectors from $\{2e_i\}$ and the black labels distinct vectors from $\{e_i+e_j:i<j\}$. A single site is affinely independent. In a mixed-site comparison the height mean must be integral and nonnegative. It cannot be $2e_i$ because some positive mass is black. If it is $e_i+e_j$, every black label in the support must have this precise vector, while all white labels contribute even entries. The signed total at black labels must therefore be odd by reduction of the $i$th entry modulo two. This is impossible. $\square$

In the [localized simplex setting](replacement.md#the-projected-geometry), take all centers white. It is enough that for each center the sum of the integer weights of its black corners is **positive and even**. Indeed every signed corner total is the same integer multiple of its prescribed weight and all corners occur in the positive average. Taking all corners black therefore works for every family with even denominators, regardless of overlaps, with up to three labels at each center and corner. For a family of odd denominators the same method works whenever one can select black corners meeting that weighted parity condition. This gives a finite test by binary linear equations together with one nonemptiness condition per set of corners.
