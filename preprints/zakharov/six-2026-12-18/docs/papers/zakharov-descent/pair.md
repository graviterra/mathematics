# One pair among full corners

[Descent](README.md) · [Remaining populations](translated.md) · [Signed lattices](exceptional.md) · [Quadrilateral balance](balance.md)

**Theorem.** In any rational projection of an admissible array leaving two free coordinates, a site with at least three labels cannot be the weighted mean of other sites with one two-label summand of weight one and only four-label summands besides it. The weights are positive integers and their sum is $m$. We retain **three labels** at the center.

The proof uses a finite enumeration for the type 1 triangle. Its inputs, rejection rules and counts appear below. The result is a written argument without a formal verification.

The following arguments do not require localization or even affine independence of the original corners. Replace the corners by formal simplex vertices and the center by the corresponding barycentric point, retaining all heights. Every old rational projection row is a rational linear combination of the new projection rows. On each restriction every old rational-valued row is therefore still available. Thus admissibility survives. This is the [simplex pullback](balance.md#a-deficit-inequality-with-no-localization-assumption).

Activity excludes deficiency greater than one. Deficiency one is excluded by [the endpoint argument](translated.md#what-deficiency-one-can-still-allow). Its proof uses only the one prescribed mean. Thus we can use common rational coordinates on this restriction. If $m=2$, the nine labels have projected levels $0,1,2$ with multiplicities $2,3,4$. The total of the integral level row is eleven, contradicting [the nine-label congruence](https://arxiv.org/pdf/2612.26343#page=15). Take $m\ge3$.

## Geometry of the signed heights

Apply the [signed lattice construction](exceptional.md#the-lattice-and-its-sections), now using the corner of size two for the weight-one anchor. In lattice coordinates let $C$ be the three noncollinear integral center heights and write
$$
mM=E+K_1+\cdots+K_{m-1},\qquad Q=\operatorname{conv}(M\cup C),
$$
where $E$ is an integral segment and the full copies $K_i$ are integral trapezoids, including parallelograms. All polygons are convex hulls of the corresponding labels. No point of $C$ lies in $M$. The interior of $Q$ contains no lattice point, and the same boundary test applies. In particular, a lattice point strictly between a center and a point of $M$ is forbidden if the latter can be represented using both endpoints of a primitive parallel edge of one summand.

The [one-coordinate inequality](replacement.md#an-elementary-restriction-with-one-free-coordinate) applies on a supporting line of $Q$ meeting $M$ and carrying center labels. Use every corner's corresponding exposed labels. Their normal readings interpolate the center level, so only one further height coordinate is needed. The number of center labels there cannot exceed the number of copies with a singleton exposed face.

Use the [classification of maximal lattice-free sets and the contact coordinates](balance.md#reduction-to-a-quadrilateral) for a maximal container of $Q$.

## Splits

In a split take its two bounding levels to be zero and one. Both are occupied by center labels. The total width in the normal coordinate across copies is at most $m$, and each full copy contributes at least one. If $E$ has width one, every full copy splits into pairs on its two levels and only $E$ contributes singleton extrema. Summing the one-coordinate bound at both ends gives at most two center labels.

If $E$ has width zero and the total width is $m-1$, every full copy again splits into pairs. At least one end of $M$ is at a bounding level by integrality in units of $1/m$. That end permits no center label. If the total width is $m$, just one full copy has width two. It contributes at most two singleton extrema altogether, again insufficient.

## Type 3 triangles

Here all three lattice contacts of the containing triangle are center labels. Therefore $M$ contains **no lattice point**. Use [the triangle cost and norm estimates](exceptional.md#a-norm-adapted-to-the-containing-triangle) with $h$ horizontal and vertical coordinate the first coordinate in the contact chart. Recall that
$$
\sigma\le\tau,\qquad \sigma+\tau>1,\qquad
w(h)=\sigma,\qquad w(u_j)\ge\tau,\qquad
w(u_j)+w(u_k)\ge1+\sigma\quad (|j-k|\ge2).
$$
Here $u_j=(1,j,-1-j)$ and $w(v)\ge1$ for vertical displacement of absolute value at least two. The sum of costs is at most $m$. Each full copy costs at least $\sigma+\tau$. In the decomposition of a trapezoid into its short base segment and a triangle, either transverse edge may be used together with the short base for a lower bound on cost.

We show that all edges are parallel to three unimodular directions $h,u_j,u_{j+1}$, with the same orientation for all nondegenerate triangle summands. We give the details of the cost change caused by replacing the triangle in the earlier proof with a segment.

**Nonhorizontal segment.** If $E$ is nonhorizontal, its cost is at least $\tau$. It has vertical width one, as cost at least one would already exceed the total budget with the $m-1$ full copies. The [three-direction proof](exceptional.md#the-cost-forces-three-directions) now applies provided some full copy admits a pair of nonhorizontal segments, meaning a short base and a transverse edge that are both nonhorizontal. Indeed that proof uses the original triangle only for the lower bound $\tau$, its width one, and checks on pairs of selected edges. Pairs of edges within the original triangle are no longer needed.

If no such full copy exists, every full copy has parallel horizontal sides, of lengths at least one. Every vertical section level of its height range therefore gives horizontal length at least one. The segment has vertical width one. Choose any integer level of $mM$ divisible by $m$, possible since the total vertical width is at least $m$. It can be realized using an endpoint of $E$ and integral levels of all full copies. If a full copy has vertical width at least two, it costs at least $1+\sigma$, impossible with $E$ of cost at least $\tau$. Thus all full levels selected are endpoints. The resulting horizontal interval has integral endpoints and length at least $m-1$, so contains a multiple of $m$. This would give a lattice point in $M$.

**Horizontal segment.** If $E$ is horizontal and no full copy admits a nonhorizontal pair, take a vertical level divisible by $m$ in the integral range of $mM$, which has width at least $m-1$. There is a horizontal interval there of length at least $m$, counting $E$, giving the same contradiction.

Thus some full copy admits a nonhorizontal pair and costs at least $2\tau$. No short base or transverse edge of any full copy can have vertical displacement of absolute value at least two. If it can be paired with a nonhorizontal segment its copy and $E$ would cost at least $1+\tau+\sigma>2$. Otherwise the copy, $E$ and a separate nonhorizontal pair cost at least $1+2\sigma+2\tau>3$. The excess of the longer base over the shorter one, viewed as an edge of the triangle summand, cannot have vertical displacement of absolute value at least two either. In that event the triangle would cost at least one and the base at least $\tau$.

Every full copy now has vertical width one or two, with width two exactly when a nonhorizontal pair is available. Indeed the base contributes zero or one to the width. The triangle summand contributes zero or one, since all three of its edge displacements are bounded by one vertically. If there is only one copy of width two, take an integral level divisible by $m$ in the range of $mM$. It can be obtained by choosing an integral level in every copy. The width-two copy has a lattice point at each of its three levels, by taking endpoints in its segment and triangle decomposition. The other $m-2$ full copies have horizontal edges at both levels, and $E$ is horizontal. Thus we obtain an interval with integral endpoints and length at least $m-1$, a contradiction.

There are consequently at least two full copies admitting nonhorizontal pairs. This offsets the lower possible cost $\sigma$ of $E$. Specifically, $E$ cannot have length two or more because with one such pair it would cost at least $2\sigma+2\tau>2$. A horizontal short base or transverse edge of length at least two would cost, with its independent segment, $E$ and one separate nonhorizontal pair, at least $3\sigma+3\tau>3$. If the excess of horizontal base lengths is at least two, the copy itself costs at least $3\sigma$. With $E$ and two separate nonhorizontal pairs this gives $4\sigma+4\tau>4$.

In particular all short bases and transverse edges are primitive, and base lengths differ by at most one. Among the nonhorizontal selected directions $u_j$ no two indices can differ by at least two.

* A base and a transverse edge with such indices cost at least $1+\sigma$. Including $E$ and a separate nonhorizontal pair gives $1+2\sigma+2\tau>3$. The two transverse edges of a single copy cannot have such indices since their difference before orientation is either zero or the primitive base vector, whose vertical displacement is at most one.
* In two different full copies the selected directions cost at least $1+\sigma$ together. If both copies admit nonhorizontal pairs, the other two segments cost at least $2\tau$, giving $1+2\sigma+2\tau>3$ with $E$. For each copy not admitting such a pair the lower bound on its other segment drops from $\tau$ to $\sigma$, but there is a separate nonhorizontal pair costing $2\tau$. The replacement increases the number of copies by one and the lower bound by $\sigma+\tau>1$.

This proves the three-direction assertion in both cases. Opposite triangle summands would together cost at least $\sigma+2\tau$ by the difference body formula in the earlier proof. Their two short bases cost at least $2\sigma$. Including a nonhorizontal $E$ would already give $3\sigma+3\tau>3$. With a horizontal $E$, either one of the two bases is nonhorizontal, giving the same bound, or include a separate nonhorizontal pair to obtain $4\sigma+4\tau>4$.

**Residues.** Use the [three-direction coordinates](exceptional.md#three-common-edge-directions) with the common triangle orientation. For $s$ nondegenerate triangle summands the remaining $2m-1-s$ segments include $E$. Thus the translated polygon is
$$
P=\{0\le x_i\le W_i,\ \textstyle\sum_i x_i=D\},\qquad
D=2m-1,\quad W_i=D-n_i,\quad \sum_i n_i=2m-1-s .
$$
Here $n_i$ counts the segments omitting $i$. Each copy contributes at most one to each $n_i$, so $W_i\ge m-1$. Take the three residue representatives in $[0,m-1]$ of the image of the original lattice under scaling and translation. Their sum is $2m-1$ or $m-1$. In the first case these representatives give a lattice point of $M$. In the second we can add $m$ to one of them and still meet the bounds. Otherwise the representatives would sum to at least $\sum_i(W_i-m+1)=m+1+s$. This contradicts the absence of lattice points in $M$.

## Quadrilaterals extending past the four contact levels

In the standard quadrilateral chart suppose $M$ extends past both ends of $[0,1]$ in both coordinates. Use [the selected edge normals and balanced weights](balance.md#replacing-the-four-normals) there, with $B\ge1$. For $a_i,b_i$ the absolute components of the selected primitive edge normals, the primitive edge directions have vertical displacement of magnitude $a_i$. Write $\sigma_3$ for the sum of the three smallest weights. Now three contact inequalities are strict, so
$$
\mathcal C(mM)\le m(1+B)-\sigma_3 .
$$
A direction with $a_i\ge2$ costs at least $2B$. In $E$ this is impossible since the $m-1$ full copies cost at least $1+B$ each. In a full copy use the additional independent segment of cost at least one and the cost at least one of $E$. This gives at least $2B+2$ between them, also impossible. Thus all $a_i=1$, whence $\sigma_3>1$ because the weights are $x,x,1-x,1-x$ with $0<x<1$.

Now $E$ must be horizontal, since cost at least $B$ leaves savings at most one. Each full copy must have vertical width one. Indeed vertical width at least two gives cost at least $2B$ directly by the segment joining extreme vertices. With $E$ this again leaves savings at most one. But then the vertical width of $M$ is $(m-1)/m$, contrary to the assumed extension. If the extension condition fails, the [quadrilateral to triangle reduction](balance.md#reduction-to-a-quadrilateral) applies.

## Type 1 triangles

Here is a finite exclusion. Use the coordinates and side tests of [the independent type 1 calculation](quadrilateral.md#the-type-1-triangle-is-impossible-including-equality). In the triangle $2\Delta$ subtract each summand's three coordinate minima. The sum of the subtractions is a nonnegative integral vector $z$. Add it back to the segment only. Before adding it back, each full polygon has integral coordinate sum at least two and the segment at least one. The degrees plus $\sum_i z_i$ sum to $2m$. Hence the data outside the degree-two full polygons are one of the following.

* A degree-one segment translated by one of $e_1,e_2,e_3$.
* A degree-two segment.
* A degree-one segment and one degree-three full polygon.

For degree $n$ and population $r$ enumerate the $r$-element subsets of the integral triples of sum $n$ with nonnegative entries. Require coordinate minimum zero in every position before adding $z$. At four vertices require a convex quadrilateral with two opposite sides parallel. There are three possible degree-one segments, six degree-two segments and 48 degree-three quadrilaterals. Thus there are $9+6+3\cdot48=159$ exceptional lists above.

The ordinary degree-two full polygons have six possible shapes. Each contains the midpoints of $2\Delta$ in its convex hull, by [the six-shape description](quadrilateral.md#testing-the-six-possible-center-heights). Cap their individual multiplicities at two. This preserves the possibility of survival under the tests below in the necessary direction. Removing an ordinary polygon shrinks the interval of differences from the midpoint on each side, as its own interval contains the midpoint. Hence any midpoint membership or strict extension beyond a midpoint after removal would also hold before. A pure vertex lies in the sum at its maximal coordinate value precisely when every summand contributes that entire coordinate sum at the vertex, unchanged by capping. Primitive-edge marks are unchanged. A lower bound of one or two on a singleton count is preserved by capping. Since at least one exceptional summand remains, the new total still has $m\ge3$ whenever the old one did.

For clarity, the following enumeration rules give the full check. Represent an integral point by its three digits. In each of the $159\cdot3^6$ lists of summands $S$, discard lists shorter than three. For each side $x_k=0$ use either of the other coordinates $x_i$ along the side. For each summand take its vertices on this side. If some summand has none, skip the side. Otherwise let $[l,h]$ be the sum of the intervals of these coordinates, and let $J$ be the list of $i$-coordinates of the selected center labels on the same side.

1. Reject if $|J|$ exceeds the number of summands having a singleton on the side, by the one-coordinate inequality.
2. Reject if $m j\in[l,h]$ for any $j\in J$.
3. If any summand's interval has length one, reject if $0\in J$ and $h>m$ or if $2\in J$ and $l<m$, by the primitive boundary test.
4. If $J$ has two adjacent integers, reject if $l<m\min J$ or $h>m\max J$. In this case the nearer center would be a positive average of the other center and a point farther along the side. One may give the nearer center itself a small positive weight as well.

All five possible noncollinear center triples up to coordinate permutations are listed below. Each row checks $115662$ lists after the length cutoff. To reproduce the individual rejection counts, loop over $k=1,2,3$ in order and apply the four tests in the displayed order at each side before moving to the next. Count only the first rejection in a list.

| Center triple | Test 1 | Test 2 | Test 3 | Test 4 | Surviving lists |
|---|---:|---:|---:|---:|---:|
| 002 011 101 | 37238 | 77613 | 772 | 39 | 0 |
| 002 011 110 | 36256 | 76462 | 2906 | 38 | 0 |
| 002 011 200 | 37243 | 76417 | 1964 | 38 | 0 |
| 002 020 200 | 36949 | 160 | 78553 | 0 | 0 |
| 011 101 110 | 8685 | 106977 | 0 | 0 | 0 |

## Type 2 triangles

Normalize the long side to $y=0$ and its two other contacts to $(0,1),(1,1)$ as in [the triangle calculation](exceptional.md#a-boundary-condition-for-the-other-two-triangle-types). At least one nonbase contact is a center, say $(0,1)$, since the three center labels are noncollinear. By an integral shear fixing level one we may arrange that two consecutive interior base contacts are $(0,0),(1,0)$. Thus the containing triangle has inequalities
$$
y\ge0,\qquad x\ge s_0(y-1),\qquad x\le1-t_0(y-1),
\qquad s_0,t_0>0 .
$$
The maximum height of $M$ is greater than one, by the split exclusion.

### Selecting the supporting slopes

Choose $s,t\ge0$ so that
$$
x\ge s(y-1),\qquad x\le1-t(y-1)
$$
on $M$, strictly at a side whose contact is a center. These new inequalities need hold only on $M$. A zero slope will be chosen only with a strict inequality. Each positive slope will be chosen from an actual edge normal of $M$.

Here are the details for the right inequality. If $\max_M x<1$, take $t=0$. Otherwise minimize the convex piecewise linear function
$$
f(t)=\max_{(x,y)\in M}\{x+t(y-1)\},\qquad t\ge0.
$$
It grows to infinity and $f(t_0)\le1\le f(0)$. The rightmost minimizer is positive. There are at least two distinct maximizing vertices there, since a single maximizing vertex would give an affine function locally, inconsistent with the right endpoint of the minimum. This supplies an actual edge normal. If $(1,1)$ is a center, the minimum is strictly below one. Indeed if $f(t_0)=1$, the maximizing face misses that contact and lies entirely on one side of $y=1$. A sufficiently small change of $t_0$ makes the inequality strict. The left side follows by reflection.

Suppose both slopes are zero. Then $0<x<1$ throughout $M$, so the horizontal width of $mM$ is at most $m-2$ by integrality. The $m-1$ full copies alone give width at least $m-1$. Thus $R=s+t>0$.

### An arithmetic bound on the slopes

Use the cost given by the three normals $(-1,s),(1,t),(0,-R)$, which sum to zero. Its value on a segment with displacement $(u,v)$ is
$$
w(u,v)=\max\{|u-sv|,\ |u+tv|,\ R|v|\}.
$$
In particular $w(u,v)\ge |u|$ by interpolation. Every nonzero integral vector therefore costs at least $\min(1,R)$ and each independent pair costs at least $1+R$ in total. For the latter assertion, when $R\ge1$ at least one vector has nonzero vertical component, and when $R\le1$ at least one has nonzero horizontal component. Thus every full copy costs at least $1+R$.

Write $d_s,d_t$ for the positive reduced denominators, using one for slope zero. The support of the integral polygon $mM$ saves at least $1/d_s$ on the left. If the right inequality is strict it also saves at least $1/d_t$. The base saves $R\min_{mM}y$. Hence the total cost is at most
$$
m(1+R)-1/d_s-R\min_{mM}y
$$
before any right saving. For either positive slope with denominator $d$ the primitive tangent to its exposed edge has vertical component of absolute value $d$. One summand supplies this edge direction. If it is a full copy use the extra independent segment in that polygon and the segment $E$, each costing at least $\min(1,R)$. If it is $E$ use the full lower bound for all $m-1$ other copies. Either way,
$$
dR+1/d_s\le2\max(1,R). \tag{1}
$$

If $R\ge1$, both slopes are integral by (1). The full copies and $E$ together cost at least $(m-1)(1+R)+1$. Thus there is at most $R-1$ of excess above this bound, and $\min_{mM}y=0$. A singleton lower face costs at least $R-1$ of excess. For $E$ this follows from its nonzero vertical component. A full polygon with only one lower vertex has vertical width at least two, so its cost is at least $2R$. If both nonbase contacts are centers, the right saving of one leaves at most $R-2$, whereas at least one singleton lower face is required by the center on the base. Otherwise the two base centers require at least two singleton lower faces. Thus $2(R-1)\le R-1$, forcing $R=1$.

If $R<1$, both slopes cannot be positive. For the larger denominator $d$ we would have $dR\ge2$ in (1). At least one is zero. The full copies and $E$ already cost at least $(m-1)(1+R)+R$, leaving room for total savings of at most one. This same savings bound holds when $R=1$. In either case $R\le1$, a zero right slope would give a strict right saving of one besides the left saving, which is impossible. Thus
$$
s=0,\quad t=R>0,\quad \min_M x=1/m,\quad
\min_M y=0,\quad \max_M\{x+t(y-1)\}=1 .
$$
All individual lower bounds on cost are equalities. The only upper center is $(0,1)$ and there are two base centers. By (1), $t=1/d_t$ when $R<1$.

### The reciprocal slope below one

When $t<1$ each full copy costs $1+t<2$, so has integral horizontal width one. The segment costs $t<1$ and is vertical of length one. Consequently $\max_M x=1$. At $x=1$ each full copy supplies a vertical edge of length at least one and the segment supplies another. Since the section of $M$ is confined to $0\le y\le1$, this whole interval occurs. In particular $(1,0),(1,1)\in M$.

The selected right support is an actual edge through $(1,1)$. It contains a point with $x<1$, hence $y>1$. The original right inequality applied there gives $t_0\le t<1$. The two integral base centers have abscissas at most $1+t_0<2$. Neither equals $(1,0)$, so both lie to its left. The nearer one is a strict average of the farther one and $(1,0)\in M$, impossible by the same positive comparison as in side test 4 above.

### The unit slope

Now $t=1$. The new triangle for $M$ is $x,y\ge0$, $x+y\le2$. Its three coordinate minima in the order $x,y,2-x-y$ are $1/m,0,0$. Subtract the three minima from each individual summand as in the type 1 calculation. Thus in these coordinates
$$
mM=e_1+E'+\sum_{i=1}^{m-1} K_i' ,
$$
where $E'$ is a degree-one segment and each $K_i'$ one of the six ordinary degree-two quadrilaterals. This follows also by summing the minimal possible degrees, which already give $2m-1$.

In each ordinary polygon the maximum of any coordinate is attained on both incident sides of the simplex. Indeed it contains the corresponding pure vertex when its maximum is two, and it contains the two corresponding midpoints otherwise. The same assertion holds for the degree-one segment, with the corresponding simplex vertex if present and maximum zero otherwise. Consequently the maximum of $y$ on $M$ occurs on $x+y=2$. It exceeds one, so $t_0\le1$. Both base centers thus have abscissa at most two.

The maximum of $x$ on $M$ also occurs on its base and is at least one, by the shift $e_1$ and the $m-1$ full copies. This maximum must be strictly between the two base centers. Otherwise a center lies in $M$ or is an average of the other one and this maximum. Hence the right center is $(2,0)$. If any summand has a base edge of positive length, then the difference of the two center abscissas is at most two. Indeed the length of such an edge is one or two. If the center difference is larger, move the left center by that integer length toward the right one. The resulting integral point strictly inside the center segment admits an all-positive average on all the base labels and centers, by giving sufficiently small weights to the base labels and adjusting the two center weights. It also has a signed representation obtained by adding the chosen edge difference to the left center. This is forbidden. Thus both centers belong to the new triangle, contradicting the type 1 exclusion.

Finally if every summand has a singleton on the base, each ordinary polygon is the convex hull of $2e_2$ and the three midpoints, and $E'$ includes $e_2$. Thus the top point of $M$ has $(x,y)=(1/m,(2m-1)/m)$. The original left inequality there gives $s_0\le1/(m-1)<1$. Again both integral base centers are nonnegative and the type 1 exclusion applies.

This finishes all the triangle cases. Together with the quadrilateral and split arguments it excludes the three-label center with one weight-one pair and all other corners full. $\square$

## Sharp deficit at a three-label center

For a three-label center the [general deficit bound](balance.md#a-deficit-inequality-with-no-localization-assumption) gives $\sum_i b_i(4-n_i)\ge2$. Equality can now occur only with **two triple summands**, counted with repetition, and all other summands full. The [nine-label example](balance.md#why-the-right-side-stops-at-two) realizes equality with two distinct triples. This conclusion holds without localization.
