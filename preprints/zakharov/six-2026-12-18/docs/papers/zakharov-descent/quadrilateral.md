# Two adjacent diagonal contacts suffice

[The double center and its signed lattice](exceptional.md)

The [balanced-normal proof](balance.md) treats arbitrary quadrilaterals. This note gives a separate proof in a special case and an independent finite check for triangles of type 1.

Use the notation $L=\mathbb Z^2,M,Q,m$ of the double-center argument. There are $m-1$ full corner polygons, counted with weights, and one triangle. The convex hull $Q$ of their mean $M$ and the two distinct center heights is lattice-free in its interior. Neither center is in $M$. The polygon $mM$ has integral vertices.

**Proposition.** Suppose $Q$ lies in a quadrilateral with the four contact points $(0,0),(1,0),(1,1),(0,1)$ on its four respective sides, each in the relative interior. The normals point strictly into the four corresponding quadrants. Assume that $M$ extends past both 0 and 1 in both coordinate directions. If two adjacent sides of this quadrilateral are diagonal (of slopes $1$ and $-1$), and $M$ lies strictly inside the corresponding half-plane at any of these two contacts which is a center, the exceptional pattern is impossible.

The straddling assumption separates the quadrilateral question from the triangle question. For instance if $M$ lies in $x\ge0$, then $Q$ does too. Indeed the only lattice points of the quadrilateral are the four contacts. Every other lattice point lies strictly beyond the supporting line at the contact in its quadrant. The line $x=0$ and the two original lines through $(1,0),(1,1)$ then give a lattice-free triangle containing $Q$. At $x=1$ its open section is $(0,1)$ and at larger abscissas the section is even more restricted.

## Choosing normals

Put the diagonal contacts at the top, with normals $(1,1),(-1,1)$. At each lower contact take a primitive **edge normal of $M$** in the corresponding strict quadrant. Its half-plane through the contact must contain $M$, strictly if the contact is a center. Such a normal exists. For example at the origin start with the original separating normal and express it as a nonnegative combination of the two adjacent edge normals at a maximizing vertex of $M$. On this cone the support function $h_M$ is linear. Cut the cone by the closed negative quadrant. Any new boundary ray on an axis has strictly positive support by straddling. Thus some edge normal in the open quadrant has nonpositive support. If the origin is a center, it is outside $M$. In the equality case for the original normal, its maximizing face does not contain the origin. Tilt the normal slightly within the quadrant to obtain strict separation, using a linear form strictly negative on that face. This works because the polygon has finitely many vertices. The same argument applies at the other contact after translating and reflecting.

Write the resulting four primitive normals in order as
$$
(-a,-b),\quad(c,-d),\quad(1,1),\quad(-1,1)
$$
with $a,b,c,d$ positive integers. In particular $M$ has edges parallel to $(b,-a)$ and $(d,c)$. Each such direction occurs in a summand, since an exposed face of a Minkowski sum is the sum of the corresponding exposed faces.

## The support-function budget

Multiply the four normals by positive weights $\lambda_i$ giving vectors $N_i$ of sum zero. Put
$$
C(R)=\sum_i h_R(N_i),\qquad
w(v)=\tfrac12\sum_i |N_i\cdot v|,\qquad
A=w(1,0),\quad B=w(0,1).
$$
The cost $C$ is translation invariant, additive on Minkowski sums and monotone. On the segment $[0,v]$ it equals $w(v)$, which is at least every $|N_i\cdot v|$ by balance. Let $\sigma$ be the sum of the two smallest weights. The four contact inequalities give
$$
C(mM)\le m(A+B)-\sigma . \tag{1}
$$
Indeed their right sides sum to $m(A+B)$ by the signs of the normals. Each of the two center contacts has a strict inequality, so integrality before weighting saves at least one unit there.

For both choices below, every nonzero lattice vector has cost at least $\min(A,B)$ and every independent pair contains a vector of cost at least $\max(A,B)$. Thus the triangle costs at least $\max(A,B)$ and every full polygon costs at least $A+B$. For the latter assertion each full polygon is a trapezoid by the [diagonal argument](replacement.md#which-shapes-need-this-test). It contains a lattice parallelogram with one side in any specified edge direction. Indeed take a nonparallel side joining the bases and translate it one primitive step along the bases toward their other endpoints. This works for either side joining the bases and also supplies the base direction.

If $u$ is a primitive edge direction of any summand, these bounds imply
$$
C(mM)\ge(m-1)(A+B)+w(u).
$$
For an edge of the triangle use its segment. For a full polygon use its parallelogram just described, with the other direction costing at least $\min(A,B)$, and take the usual bound on the triangle. Therefore
$$
w(u)+\sigma\le A+B \tag{2}
$$
for both $u=(b,-a)$ and $u=(d,c)$.

## The two choices of weights

**Case $b/a+d/c\ge2$.** Take weights
$$
\left(\frac{2c}{bc+ad},\frac{2a}{bc+ad},1,1\right).
$$
They balance and $A=1+2ac/(bc+ad)\le2=B$. The two top normals imply $w(x,y)\ge |x|+|y|$, proving the bounds used above since only the horizontal direction can cost less than two. Equation (2) forces $a+b,c+d<4$. If both are two the weights are all one and the triangle and full bounds alone give equality in (1) as a possibility. In fact the triangle costs at least three. Its cost is the sum of its widths in $x+y,x-y$, and widths one in both are impossible because a unit square has only two lattice points with matching coordinate parities.

Otherwise one of the sums is three. Up to exchange the two ratios $b/a,d/c$ can only be $(2,1),(2,2),(2,1/2)$. In these cases $(A,\sigma)$ equals $(5/3,4/3),(3/2,1),(9/5,6/5)$ respectively. In each case $3+\sigma>A+B$, contradicting (2).

**Case $b/a+d/c<2$.** Put $p=b/(a+b),q=d/(c+d)$. Take weights
$$
\left(\frac1{a+b},\frac1{c+d},q,p\right).
$$
They balance and $A=1,B=p+q<1$. The latter follows from $(b/a)(d/c)<1$. When $x,y$ are both nonzero integers of the same sign, the first weighted normal gives $w(x,y)\ge1$. For opposite signs the second gives the same. Only the vertical direction can cost less than one, as required.

The top normals show $w(b,-a)\ge b$ and $w(d,c)\ge d$. Thus (2) forces $b=d=1$. Assume $a\ge c$ by reflection. Then $p=1/(a+1)\le q=1/(c+1)$, $\sigma=2p$, and the second weighted normal gives
$$
w(1,-a)\ge \frac{c+a}{c+1}=1+(a-1)q.
$$
Here $a\ge2$ by the case assumption. Consequently $w(1,-a)+\sigma>1+p+q=A+B$, the last contradiction. $\square$

The proof applies in any unimodular coordinates with the indicated contacts. It leaves quadrilateral containers without the two adjacent diagonal inequalities and their stated strictness at the centers.

## The type 1 triangle is impossible, including equality

This independent argument uses the same boundary test. It closes the type 1 equality case of the [triangle budget](exceptional.md#a-boundary-condition-for-the-other-two-triangle-types). It includes a finite integer calculation.

**Theorem.** The exceptional double center cannot have $Q$ contained in a maximal lattice-free triangle of type 1.

Use integral barycentric coordinates in which the containing triangle is
$$
2\Delta=\{x\in\mathbb R_{\ge0}^3:\ \textstyle\sum x_i=2\},
$$
and the contact plane lattice consists of the integer points of the plane $\sum x_i=2$. Indeed its three edge midpoints form a unimodular triangle, as in the triangle budget, so sending them to the three edge midpoints of $2\Delta$ is unimodular. Use the strict-budget result cited above to assume $M$ meets all three sides.

Use integral coordinates for each summand as in [the signed lattice construction](exceptional.md#the-lattice-and-its-sections), then subtract its three coordinate minima. These subtractions sum to zero since $mM$ touches all three coordinate planes. Each summand is now a polygon in $n\Delta$ with every coordinate minimum zero, for a positive integer $n$. The $m$ integers sum to $2m$. A full summand needs $n\ge2$ since $\Delta$ has just three lattice points. Thus exactly one of the following occurs.

* The triangle has $n=2$ and all full summands have $n=2$.
* The triangle is $\Delta$, one full summand has $n=3$, and all other full summands have $n=2$.

Call the triangle, together with the $n=3$ summand if present, the exceptional summands. All remaining summands are called ordinary in the rest of the calculation.

An ordinary polygon is determined by the nonempty proper subset $J\subset\{1,2,3\}$ of pure vertices $2e_i$ that it contains. If $|J|=1$, take that vertex and all three midpoints. If $|J|=2$, take those two vertices and the two midpoints off their joining line. Indeed three pure vertices would leave no fourth extreme point, no pure vertices supply only three points, and an included midpoint on the segment joining two pure vertices cannot be extreme. Each of the six possibilities contains all three midpoints in its convex hull.

### Testing the six possible center heights

The center heights are distinct lattice points in $2\Delta$. For the multiset of summands $K$, including repetitions, define
$$
H_i=\sum_K\max_{v\in K}v_i,\qquad
R_{ij}=\sum_K\max_{v\in K,\ v_k=0}v_i\quad
(\{i,j,k\}=\{1,2,3\}).
$$
Mark the pair $ij$ if any summand has a unit segment as its exposed face $v_k=0$, equivalently if the maximum and minimum of $v_i$ on that face differ by one. The face of $mM$ on this plane has coordinate $i$ ranging from $2m-R_{ji}$ to $R_{ij}$. Hence the following tests are necessary.

1. Reject the whole choice if any $H_i\le m$, by the [width theorem](exceptional.md#a-unit-direction).
2. Count the midpoint $e_i+e_j$ only if $R_{ij}<m$ or $R_{ji}<m$, because otherwise it belongs to $M$.
3. Count $2e_i$ only if $H_i<2m$. Discard it also if for some $j$ the pair $ij$ is marked and $R_{ji}>m$. In this last case there is a point of the relative interior of the face of $M$ strictly beyond the midpoint when viewed from $2e_i$. It can use both endpoints of the marked segment with positive coefficients. To see this, mix a small positive amount of the mean of all the exposed labels into a nearby representation on the face. The midpoint then violates the boundary test with the primitive difference supplied by that segment.

There is a uniform finite range for the six ordinary counts. In $H_i-m$ and $R_{ij}-m$ each ordinary polygon contributes exactly $\mathbf 1_{i\in J}$. The exceptional summands together contribute at least zero to $H_i-m$ and at least $-1$ to $R_{ij}-m$. In the second case above the latter bound uses the contribution zero from $\Delta$. Thus replacing any ordinary count greater than two by two, and reducing $m$ accordingly, preserves the signs of all these differences. It also preserves whether $H_i=2m$, since equality requires every summand individually to attain its entire coordinate sum at $i$. Marks are unchanged as well.

### Reproducing the count

In the table each three-digit string denotes one vertex in the displayed integral coordinates. The first four rows give the exceptional triangle directly. In the other ten rows take the four listed vertices and also include $\Delta$ as the triangle. The counts include all $3^6=729$ choices, even those with too few full polygons.

| Exceptional vertices | Rejected by width | Zero candidates | One candidate |
|---|---:|---:|---:|
| 002 011 110 | 51 | 678 | 0 |
| 002 011 200 | 27 | 699 | 3 |
| 002 020 200 | 0 | 729 | 0 |
| 011 101 110 | 73 | 656 | 0 |
| 003 012 102 120 | 27 | 702 | 0 |
| 003 012 111 120 | 27 | 699 | 3 |
| 003 012 111 300 | 27 | 702 | 0 |
| 003 012 201 210 | 27 | 702 | 0 |
| 003 012 210 300 | 27 | 702 | 0 |
| 003 021 111 120 | 27 | 702 | 0 |
| 003 021 120 201 | 0 | 729 | 0 |
| 003 021 120 300 | 0 | 729 | 0 |
| 012 021 102 120 | 27 | 702 | 0 |
| 012 021 201 210 | 0 | 726 | 3 |

Here are explicit enumeration rules for both parts of the table.

* For $(n,r)=(2,3),(3,4)$ take all $r$-element subsets of the triples $(x,y,n-x-y)$ for $0\le x\le n$, $0\le y\le n-x$, with integer $x,y$. Require minimum zero in each coordinate. Work in the first two coordinates and keep the subset if some order of its vertices gives strictly positive determinants of successive edge pairs cyclically. For four points require also a vanishing determinant of opposite edges in this order, by the trapezoid property. Of the sets related by coordinate permutations keep the lexicographically least sorted list of triples.
* For each retained list take one count in $\{0,1,2\}$ independently for each nonempty proper $J$. Form the summand multiset above and put $m$ equal to its length. Compute the maxima and marks using just the vertices. After the width rejection, count one for each unordered pair passing test 2 and one for each index passing test 3. Increment the column for this total.

Each row sums to 729. No selection leaves two candidates, contradicting the two distinct center heights. This proves the theorem. $\square$
