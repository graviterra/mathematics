# One singleton opposite a four-label center

[Translated heights](translated.md) · [The signed lattice](exceptional.md#the-lattice-and-its-sections)

## All even denominators

Consider a localized center with four labels. Its simplex has one singleton of weight one and all other corners full. Let $m$ be the total weight. For every **even** $m$ the [common table of corner heights](translated.md) works. Give the singleton height $(0,0)$ and each full corner the unit square. Give the center the heights
$$
(1,-1),\quad (-1,1),\quad(1,0),\quad(0,1).
$$
The center is hollow because the coordinate sum splits it into pairs on two consecutive levels.

In any mixed comparison the conditional corner mean $p$ belongs to $[0,1-1/m]^2$. The mean of the coordinate sum is integral, hence zero or one. At zero all used corner heights vanish, and the center uses only the first pair. The signed total at the center is $1-km$ for an integer $k$, so the signed first coordinate is odd. The positive first coordinate lies strictly between $-1$ and $1$ since some corner mass occurs.

At one, use the difference of the two coordinates. On the positive side the absolute difference at any corner mean is at most $1-1/m$. At a center height it is two minus the coordinate sum. For the corner mean it is **strictly less** than two minus the coordinate sum, since twice the larger coordinate is strictly less than two. Taking the weighted average gives absolute difference strictly less than one. Thus both coordinates are strictly between zero and one, impossible on the signed side. This settles even $m$ with no restriction on overlaps.

For odd $m$ this particular choice fails. At the origin take all corners at height zero and the two center labels of sum zero with equal positive weights, leaving positive mass for all corners in the prescribed proportions. This matches a signed representation taking each corner with its prescribed integer weight and the two center labels with coefficients $(1-m)/2$ each.

## A parity test with two shapes

For a family of such simplices, choose a bit $z_v$ at every full corner. A zero bit gives the unit square and a one bit gives the four points $\{\pm e_1,\pm e_2\}$. Keep every singleton at the origin. Suppose at every simplex
$$
\sum_{v\text{ full}} b_v z_v=1\pmod2. \tag{1}
$$
There is then a common rational lift, regardless of denominators or overlaps. A simplex of even denominator with all its bits zero can also be handled separately by the preceding construction.

Indeed let $d$ be the total weight of the one bits at a simplex. Translate all heights in its comparison by
$$
s=\frac{1+d}{2m}(1,1).
$$
Give the center the four heights of the unit square minus $s$. The average of the corner polygons after translation is centrally symmetric about $(1/2,1/2)$, since the unshifted squares have total weight $m-1-d$. Each square and each four-point diamond has half-width at most one in both coordinates $x+y,x-y$. The singleton has half-width zero. Thus the translated mean of the corner polygons lies strictly inside
$$
0<x+y<2,\qquad -1<x-y<1.
$$
The shifted center square lies in the closure. A mixed comparison has positive corner mass and hence has strictly interior positive mean. On the signed side the corner total is a multiple of $m$, and $ms$ is integral by (1), so the shifted signed height is integral. The open diamond contains no lattice point. At a single site both shapes are hollow by affine equivalence to a square.

The test is linear over $\mathbb F_2$. Equivalently, any subfamily in which the total weight at every full corner is even must have even cardinality. This is exactly the left-nullspace condition. One can impose equality of bits at specified corners by merging their columns modulo two, or complement the bit of any specified corner by adding its column to the right hand side. For a subfamily of even denominators using the first construction one can fix all its incident bits to zero before testing (1) elsewhere.

Localization ensures that each individual row of (1) is nonzero. This is automatic for even $m$. For odd $m$, if every full weight were even, multiply the center by $(m+1)/2$ and subtract $b_v/2$ copies of each full corner. This gives a signed affine combination equal to the positive mean with singleton numerator $(m+1)/2$ and full numerators $b_v/2$, over denominator $m$. It is distinct from the center by independence. A small amount of the original center representation can be replaced by the center itself to make the positive support include that label too. This violates localization on the simplex.

In fact under localization the full weights have gcd one. For a common divisor $g>1$ use multiplier $1+(m-1)/g$, subtract $b_v/g$ copies of full corners, and use singleton numerator $1+(m-1)/g$ and full numerators $b_v(1-1/g)$. Equivalently the new point is $(1-1/g)q+(1/g)v_0$, where $v_0$ is the singleton.

## A version compatible with the doubled triangle

Here is a different interpretation of the same bit equation, which can be used alongside the [translation test](translated.md#proof-of-the-translation-test). Use shapes
$$
S=\{(1,0),(0,1),(1,1),(0,2)\},\qquad
F=\{(0,0),(2,0),(0,1),(1,1)\}.
$$
A full corner of bit one uses $S$, the other full corners use $F$. The set $S$ is an affine unit square. The set $F$ is hollow by its two horizontal levels. Place singletons at zero, triples at the vertices of the standard simplex, and pairs at $(p_v,0),(0,1)$ with an arbitrary fixed bit $p_v$. All shapes have the same upper bounds on the coordinate sum as in the translation table. Hence that test continues to work. The preceding diamond interpretation and this one are separate global choices.

At a four-label center with one singleton of weight one and all other corners full, assume (1). Use the shifted center heights $F$, meaning actual heights $F-s$ with $s=(1/m,0)$. In a mixed comparison add $s$ to all heights. The signed result is integral as above. The positive mean lies in $2\Delta$ and satisfies $x>0$, $x+y<2$ by the corner contribution. The only possible integral point is $(1,0)$. Now all used labels have $y=0$. The center and $F$ corners have even first coordinates before the corner shift, and $S$ corners have first coordinate one. The signed first coordinate is therefore
$$
k\left(1+\sum_{v\text{ full}} b_v z_v\right)\pmod 2
$$
for some integer $k$, contrary to the required odd value.

Exactly the same construction treats a four-label center with two pair slots and otherwise full corners if
$$
\sum_{v\text{ full}} b_v z_v+\sum_{v\text{ pair}} b_v p_v=1\pmod2. \tag{2}
$$
Indeed the positive strict inequalities use the two units of deficit in the translation table, and the pair slots just add their indicated terms to the parity calculation. This is another optional linear condition, without a claim that the equations must always be consistent.

### Every center of size at most two

Assume the projected data come from an admissible array. For $r\le 2$ the [deficit inequality](balance.md#a-deficit-inequality-with-no-localization-assumption) and the translation test cover every case except a double center with one pair of weight one and all other corners full. For that case no bit condition is needed.

First take the pair bit $p$ that makes $1+p+\sum b_v z_v$ even, the sum over full corners. Use shifted center heights $(0,0),(0,1)$ with the same shift $s$. Now $x>0$ by the corner contribution and $x+y<2$ by the center contribution. At the sole candidate $(1,0)$ the signed parity again gives a contradiction.

If the chosen bit at this pair is the other one, apply the affine involution
$$
(x,y)\longmapsto(2-x-y,y)
$$
to the local construction. It preserves both $S$ and $F$ as sets and interchanges the two pair shapes up to translation by $(1,0)$. Subtract this translation at the pair corner and $1/m$ times the translation at this center, leaving the other corners unchanged. These corrections are affine in the projection on the simplex, so they preserve hollowness. The resulting local construction agrees with all the assigned corner shapes as unordered sets. Only the heights at this center need to be chosen locally. Localization guarantees that these choices never conflict at different centers.

## Restriction when the center itself is a parallelogram

The following converse calculation concerns an admissible lift, with a singleton of weight one, $m-1$ full slots and a full center whose four heights form a parallelogram. The corner weights need not all be one. Only the designated comparison is required. One may replace the sites by formal simplex vertices and their prescribed mean, as in [the deficit argument](balance.md#a-deficit-inequality-with-no-localization-assumption).

**Proposition.** One of the following holds on that simplex.

1. A rational-valued affine reading has two levels at the center. At exactly one full corner, of weight one, it has populations $1,2,1$ on three consecutive levels. Every other full corner has populations $2,2$ on two consecutive levels. The exceptional corner is a parallelogram. At the regular full corners the two pair differences are the same vector up to sign at every corner and both levels.
2. In a common rational height frame, up to translations, the center is the unit square. Every full corner is a parallelogram generated by two distinct vectors among
$$
e_1,\quad e_2,\quad e_1+e_2,\quad e_1-e_2 .
$$
Counting their occurrences with the corner weights, the two diagonal counts agree and the two axial counts are each congruent to $m$ modulo two.

In both alternatives **all full corners are parallelograms**. In particular for odd $m$ without any full corner of weight one, only the second alternative is possible.

### Reduction to a planar enclosure

Activity excludes deficiency larger than one. In deficiency one use the [normalized reading](translated.md#what-deficiency-one-can-still-allow) with center values zero and one. Otherwise use rational height coordinates modulo the projection and the [signed height lattice](exceptional.md#the-lattice-and-its-sections), now with the four center heights $C$. Explicitly, translate one center height to zero and generate the lattice by all within-site differences, including the center, and the sum of reference heights at the corners with multiplicities. This gives all signed heights above the projected center. Use a basis making this lattice $\mathbb Z^2$ and apply an affine correction in the projection to make the corners integral as well. The singleton has weight one, so it may absorb the reference sum.

Let $mM$ be the sum of the corner polygons with multiplicities, including the singleton point. Then $Q=\operatorname{conv}(M\cup C)$ has no interior lattice point, and every center label is an extreme point of $Q$ outside $M$. An interior lattice point has a representation using every label with positive mass and a signed representation above the same mean. A redundant center label gives a comparison by mixing its convex representation with the label itself. These arguments use that the rational heights together with the projected rows span the evaluation space on every restriction.

### A two-level reading

If $Q$ lies in a lattice strip, its primitive integral coordinate has two consecutive levels, each with two center labels. Apply the same endpoint argument as in deficiency one. The weighted sum of the full-corner widths is at least $m-1$ and at most $m$. In deficiency one the normalized signed coset is integral, with center heights zero and one, and the two weighted corner endpoints divided by $m$ lie in $[0,1]$. The strip also has this property. The case $m-1$ would attain an endpoint with only the singleton supplying a single label there, impossible since the center has two. Hence exactly one full corner of weight one has range two and the others have range one. At both endpoints the [one-coordinate bound](replacement.md#an-elementary-restriction-with-one-free-coordinate) requires the exceptional corner to have a singleton extreme.

The exceptional heights form a parallelogram. On this site the reading with levels $0,1,1,2$ after translation is active at level one, so there must be a second independent rational reading. In rational coordinates the four heights are a hollow trapezoid by the [diagonal argument](replacement.md#which-shapes-need-this-test). Its parallel sides cannot join the sole two labels on one level. They each join adjacent levels and hence have equal lengths. This proves the claim.

At either endpoint, the residual one-coordinate bound is tight. Normalize the scalar reading in that proof so the two center labels differ by one. The regular corner differences are nonzero integers, and their weighted sum in absolute value is at most $m-2$ by the strict interior bound on the two conditional corner endpoints. There are $m-2$ such slots. Thus each regular gap equals the center gap in absolute value. All original height differences concerned lie in the same one-dimensional kernel of the primary reading, so the vector equalities hold up to sign. The center gaps coincide up to sign because the center is a parallelogram. This gives the first alternative, including the parallelogram property of the regular corners.

### The center can be normalized to a unit square

Suppose from now on that the array has a rational basis and $Q$ is in no lattice strip. Let the center parallelogram have side vectors $a u,b v$ with $u,v$ primitive lattice vectors. By Pick's formula its interior lattice count is
$$
ab|\det(u,v)|-a-b+1=0.
$$
Thus the primitive directions are unimodular and at least one length is one. If the other length exceeds one, $Q$ cannot extend beyond either long side, since each has a lattice point in its relative interior. This would give a strip. Normalize the center to the unit square. Each center vertex strictly maximizes some linear form over $Q$ and that form has both signs prescribed by its quadrant, since the other three vertices are present.

We use a cost observation. If weighted normals $N_i$ have sum zero, the cost $\mathcal C(K)=\sum_i h_K(N_i)$ is translation invariant, additive under Minkowski summation and monotone. Here $h_K$ is the support function. A segment of displacement $v$ costs $w(v)=\frac12\sum_i|N_i\cdot v|$. Each full corner is a lattice trapezoid, so it contains a lattice parallelogram in which any specified edge direction occurs. Indeed, translate either side joining the bases by one primitive step along the bases.

### The corner mean must extend beyond every side of the square

Suppose for instance $M\subset\{y\ge0\}$. Then $\max_M y>1$, or there is a strip. At the top vertices of the square choose strict separating inequalities on $M$ of the form
$$
x>s(y-1),\qquad x<1-t(y-1),\qquad s,t\ge0.
$$
Each positive slope can be taken from an actual edge of $M$. Indeed, after translating the relevant vertex to the origin, start with a strict normal in its open quadrant. Intersect the cone of normals maximizing at a chosen maximizing vertex of $M$ with the closed quadrant. Support is linear there, so one extreme ray has strictly negative support. The upward vertical ray is impossible by $\max_M y>1$. This leaves either a horizontal normal or the normal of an edge of $M$.

Put $R=s+t$ and let $q_s,q_t$ be the reduced denominators, with $q=\max(q_s,q_t)$. If $R=0$ then $Q$ lies in the vertical strip, so $R>0$. Use the normals
$$
(-1,s),\quad(1,t),\quad(0,-R).
$$
For $h=\min_{mM}y\ge0$ and $\delta=1/q_s+1/q_t$, the strict inequalities and integrality of $mM$ give
$$
\mathcal C(mM)\le m(1+R)-\delta-Rh,\qquad
w(x,y)=\max\{|x-sy|,|x+ty|,R|y|\}.
$$
Every full corner costs at least $1+R$. Indeed $w\ge |x|$ and $w\ge R|y|$, so two independent integer directions cost at least $1+R$ together. The singleton costs zero. The total excess over these minima, plus $Rh$, is at most $1+R-\delta$.

For $q>1$ some summand has an edge of primitive direction with absolute vertical component $q$, of cost $qR$ per primitive step. This follows by taking the exposed face of the sum. Its independent companion costs at least $\min(1,R)$. Consequently
$$
qR+\delta\le 1+R+\max(1,R). \tag{3}
$$

**Integral slopes.** Here $\delta=2$. If $R>1$, any full polygon of vertical height $j\ge2$ costs at least $Rj$, by the segment between its vertical extremes. Its excess is at least $(j-1)(R-1)$, since $Rj-1-R\ge(j-1)(R-1)$ for $j\ge2$. The budget $R-1$ forces $h=0$ and at most one extra unit of vertical height over the $m-1$ baseline units. This contradicts $\max_M y>1$.

For $R=1$ reflect to take $s=0,t=1$. Necessarily $h=0$, $\min_{mM} x=1$, $\max_{mM}(x+y)=2m-1$ and each full polygon costs exactly two. Subtracting each summand's coordinate minima leaves the singleton at zero and each full polygon in $\{x,y\ge0,\ x+y\le2\}$. On $y=0$ each such polygon has maximum $x$ at least one. Indeed otherwise its only possible point on that line would be the origin and the three other lattice points would include a collinear triple with the origin. Restoring the horizontal translation by one, the face of $mM$ on $y=0$ reaches at least $m$. This contradicts extremality of $(1,0)$ outside $M$.

**Nonintegral slopes.** First suppose $R<1$ and one slope vanishes. Then $qR\ge1$ and $\delta=1+1/q$. Inequality (3) gives $(q-1)R\le1-1/q$, so $R=1/q$ and every full summand has minimum cost. As $1+R<2$ and segment cost dominates horizontal span, the horizontal span of each summand is at most one. If $s=0$ then $\min_{mM}x=1$ by equality, so $Q$ lies in $0\le x\le1$, a contradiction. Reflect for $t=0$.

If $R\ge1$ and $q>1$, (3) implies $(q-2)R+2/q\le1$, so $q=2$ and both denominators are two. For $R<1$ with both slopes positive, $R\ge2/q$ and (3) implies $(q-1)R+2/q\le2$, so $R=2/q$ and $s=t=1/q$. In both cases (3) is tight. Thus $h=0$, and the full summand supplying the specified edge uses all the excess. Every other full summand has minimum cost. That excess is positive, so **both** nonhorizontal supporting slopes come from edges of the same full polygon $K$.

For $R>1$ the excess is $R$. Every minimum-cost polygon has vertical height one. The polygon $K$ has cost $1+2R<3R$, so has vertical height at most two. This again gives $\max_M y\le1$.

For $R\le1$, including equality, the slopes are $s=t=1/q$, and the two primitive edge directions $(1,q),(1,-q)$ cost two each. Here $K$ costs $2+R\le3$. If either direction occurs along the parallel bases of the trapezoid, the other is a transverse side and the two cost at least four together. Thus both are transverse sides. Each must be a single primitive step by its cost. Oriented from one base to the other their difference is horizontal of length two or vertical of length $2q$. A vertical difference would already cost four. Hence the bases are horizontal and their lengths differ by two. The longer costs at least three. This is impossible if $R<1$.

For $R=1$ the height of $K$ is two. Every other full polygon has cost two and height one. Indeed if its height were two, translate an upper vertex to $(0,2)$ with the minimum height at zero. Both upper support functions already attain one there, so every vertex satisfies $|x|+y/2\le1$. At positive heights only $x=0$ is possible. The lattice points in this triangle are $(0,2),(0,1),(-1,0),(0,0),(1,0)$, with no four in convex position. Thus again $\max_M y\le1$. This exhausts the side cases.

### The four strict supports

Now $M$ extends beyond both ends of the unit interval in both coordinates. Apply the [normal selection and balancing argument](balance.md#replacing-the-four-normals) at all four center vertices. We recall the notation. In cyclic order $(0,0),(1,0),(1,1),(0,1)$ choose primitive normals of actual edges of $M$, strictly separating the corresponding vertex, with absolute components $a_i,b_i>0$ and $r_i=b_i/a_i$. Put
$$
A=r_0+r_1,\quad D=r_2+r_3,\quad
x=D/(A+D),\quad B=AD/(A+D).
$$
Arrange $B\ge1$ by interchanging axes as in that argument. Choose weights $\lambda_i$ making the absolute horizontal components of the weighted normals $x,x,1-x,1-x$. The weighted normals sum to zero. Then $w(u,0)=|u|$ and $w(u,v)\ge B|v|$. The full polygons each cost at least $1+B$. All four strict inequalities save an integral unit before weighting, so for $\Lambda=\sum_i\lambda_i$,
$$
\mathcal C(mM)\le m(1+B)-\Lambda .
$$
Every primitive edge direction of $M$ occurs in a full polygon together with an independent segment costing at least one. Thus
$$
Ba_i\le w(b_i,\pm a_i)\le 1+2B-\Lambda
$$
with the sign determined by the relevant edge. This gives $a_i\le2$ since $B\ge1$. It follows that $\Lambda\ge1$, so if any $a_i=2$ then $\Lambda=1$ and **all** $a_i=2$.

If all $a_i=2$, the four designated directions cost exactly $2B$ each. The polygon supplying any such direction uses at least $1+2B$, hence all the excess. Therefore a single trapezoid must supply all these directions.

Rotate by a half-turn so $A\ge D$. In particular the directions $(b_0,-2),(b_1,2)$ are distinct. They cannot occur as a base and a transverse side because that costs at least $4B>1+2B$. They must both occur as transverse sides, each of one primitive step. Orient them from one base to the other. Their difference has either vertical component of absolute value four or horizontal length $b_0+b_1=2A\ge4B$ with vertical component zero. In either case its cost is at least $4B$. This difference is also the difference of the two base vectors, so the longer base alone costs at least $4B$, a contradiction.

Hence all $a_i=1$, $\Lambda=2$. The excess available over the full-polygon minima is $B-1$. If $B>1$, a full polygon of vertical height $j\ge2$ costs at least $Bj$. Its excess is at least $(j-1)(B-1)$, so the vertical height of $mM$ is at most $m$. This contradicts extension beyond both ends of the unit interval. Thus $B=1$, and $A,D\ge2$ are integers, forcing $A=D=2$ and all $r_i=1$.

### The resulting four directions

The four inequalities now say that $mM$ has coordinate ranges
$$
1\le X+Y\le 2m-1,\qquad 1-m\le X-Y\le m-1 .
$$
All bounds are attained since the cost bound is tight. In each full summand the widths in $U=X+Y,V=X-Y$ are positive integers summing to four. Integral points have matching parities in $U,V$. For widths one and three, in either order, the bounding rectangle has just four allowed points. For widths two and two, the allowed points are either the four rectangle vertices and the center or the four edge midpoints. Only the four vertices can be in convex position in the former case. In all cases the summand is a parallelogram, generated in $X,Y$ coordinates by two of the four asserted directions up to sign.

Write the four counts as $a,b,c,d$ in the order listed in the proposition. The two equal total widths give $a+b+2c=a+b+2d=2m-2$, so $c=d$. The center of symmetry of $mM$ is $(m/2,m/2)$ by the ranges above. Twice this center modulo two is the sum of all segment generators modulo two, since the singleton and all translations are integral. Thus $a\equiv b\equiv m\pmod 2$. This proves the proposition. $\square$

**Corollary for $m=3$.** Only the first alternative is needed. Indeed in the no-strip calculation the counts would have $c=d$ and $a,b$ odd. Extension beyond both ends in each axis would require $a+c+d>3$ and $b+c+d>3$, but $a+b+c+d=4$ and $a,b\ge1$. Hence that case cannot occur.
