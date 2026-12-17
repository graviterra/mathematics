# Rigidity when the signed axes and center carry triangles

A rational unit configuration admits no equality between a strictly positive rational average of at least two distinct labels and an integer affine combination of those same labels. All its labels are vertices. Consider a rational rank-$k$ affine projection from dimension $k+2$ into the ternary cube $\{-1,0,1\}^k$. Impose no conditions on the other two rational coordinates. Suppose the center and each of the $2k$ signed unit vectors carry at least three labels.

* For $k=2$ the **sharp maximum is 18**.
* For $k=3$ the maximum is at most **40**. In the doubled case of the triangle normal form below it is at most **36**.

Consequently any 43-point unit configuration must miss this population pattern for every triple of independent ternary readings. The four-dimensional result applies also inside a larger configuration, by restricting to the inverse image of a coordinate plane. These are conditional bounds on projections. They do not establish the unrestricted value of $L(5)$.

## A common normal form

The three sites on each axis lift into a three-flat, so each carries exactly three labels by the three-dimensional bound of nine from [Peng and Wu, Lemma 2.1](https://zenodo.org/records/25066650/files/egz_rank4_stabilization.pdf#page=3). Use [the two-diagonal argument](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/plane/CLASSIFICATION.md) on each pair of axes. It uses only the two lines of three triangles with a common middle, and therefore applies after a linear change sending the two projected diagonals to the two axes. It gives the same centered shape at both ends of every axis, the same sum of endpoint centroids on each axis, and a common choice of middle type and shifted index. To align the endpoints, subtract their common average followed by the linear map sending each basis vector to the half-difference of its two centroids. Normalize the aligned triangle by an affine change of the remaining coordinates. Permuting its vertices if needed, the common axial height set and two possible central sets are

$$
 U=\{(0,0),(2,0),(0,2)\},\quad
 C_s=\{(-1,-1),(1,-1),(-1,1)\},\quad
 C_d=\{(2,2),(-2,2),(2,-2)\}.
$$

Write $C$ for the chosen central triangle. The argument uses only the three-dimensional prism classification and the explicit incompatibility witnesses in the linked note.

## A lattice obstruction in the central section

Write $P$ for the height section of the hull over zero. This section is full-dimensional in the height plane. Every interior point of $P$ is interior to the whole hull. Otherwise a supporting form at that point would be constant along the height plane and would support the projected cross at zero. In particular no point of the generated integer affine lattice over zero can be interior to $P$, by the positive-average characterization of rational interior points. The hull of $C$ and $U$ is contained in $P$, since each height in $U$ is a midpoint over opposite axes. Every central label must remain extreme and may not coincide with any average of other labels.

For any additional label with projected support size $r=2$ or 3, let $h=(x,y)$ be its height. Adding the axial labels at zero height opposite to its $r$ signs and subtracting $r$ copies of a fixed central label of height $c$ gives a signed affine lattice point over zero. Axial differences give $2\mathbf Z^2$. Also we can average the label with those opposite axial fibers. Hence

$$
 h-rc+2\mathbf Z^2\quad\text{is in the signed height lattice},\qquad
 \frac{h+r\operatorname{conv}(U)}{r+1}\subseteq P.
$$

For $C_d$, the sole coset modulo $2\mathbf Z^2$ avoiding the open triangle $x<2,y<2,x+y>0$ is the zero coset, by choosing representatives in $[0,2)^2$. Thus $h$ is even integral. Each of the three edges contains a lattice midpoint from $U$. Extending past any edge would make that midpoint interior. So $P=\operatorname{conv}(C_d)$ and the displayed containment gives $x,y\le2$ and $x+y\ge0$. Exactly six heights survive, namely $U\cup C_d$.

For $C_s$, the hull of $C_s$ and $U$ contains the square $[-1,1]^2$. Every coset except $(1,1)+2\mathbf Z^2$ has a representative interior to that hull. Indeed take both coordinates in $(-1,1]$ and observe that the two positive sides of the square, except for their endpoints, are interior. Thus $x,y$ are odd integers for $r=2$ and even integers for $r=3$. Also $(1,1)$ lies on the open edge joining $(2,0)$ and $(0,2)$. Extending past it is impossible, so $x+y\le2$.

Neither $x$ nor $y$ can be at most $-(r+1)$. If both are, $h/(r+1)$ is at or southwest of $(-1,-1)$, contradicting extremality of this central label by using the two other central vertices. If only $y$ is, parity gives $x\ge1-r$. Then $(h+(2r,0))/(r+1)$ is at or southeast of $(1,-1)$. This hides $(1,-1)$ using $(-1,-1)$ and $(2,0)$, or coincides with it as a forbidden average. Explicitly the vector from $(1,-1)$ to the new point has nonnegative first coordinate and nonpositive second, and its negative belongs to the cone generated by $(-2,0),(1,1)$. The case of $x$ alone is symmetric.

For $r=2$ equality $x+y=2$ is also impossible. Restrict to the extra label and, on its two supporting axes, both signs of the axial labels of heights $(2,0),(0,2)$. Their signed affine lattice contains the point over zero of height $(1,1)$. Add the extra label to the two opposite axial labels of height $(2,0)$ and subtract a pair of that height on opposite ends of one axis. This gives height $h$ and differences change it by any even multiple of $(1,-1)$. The target is relatively interior to the hull of the axial labels alone, the product of the diamond and the segment. The extra label is in that affine span, so one may give it a small positive weight and keep a strictly positive rational representation using all axial labels. This violates the unit condition. Therefore the only shifted heights at $r=2$ are in $C_s$. At $r=3$ the remaining possibilities are $x,y\ge-2$ even with $x+y\le2$.

## The two-coordinate plane

In the doubled case, none of the three heights in $U$ can occur at a projected corner. Together with the four axial points of that height on those two axes this would put five labels in a plane. Thus in either case every corner height is in $C$. Two opposite corners cannot use the same height, as their midpoint would be a central label.

Two adjacent corners cannot carry different heights. Their midpoint is over an axis. For $C_d$ any two distinct heights average to an element of $U$. For $C_s$ their averages are $(0,0),(-1,0),(0,-1)$, all of which either equal or hide the axial label of height zero using an axial point of positive height. Thus two occupied adjacent corners must both be singletons with a common height. In particular three corners cannot be occupied. Two opposite corners together use at most three labels. In all cases the four corners add at most three, proving 18.

For attainment take the prescribed center and axes and the full central height set over just $(1,1)$. Any bad average projects to an integral point of the resulting pentagon. These are only its five vertices and zero. A projected vertex leaves a single affinely independent fiber. At zero, in the shifted case the height must have both coordinates odd because the signed mass on axial sites is even. The only candidates in the height hull are $C_s$ and $(1,1)$. The former are extreme heights used only at zero and $(1,1)$ in the base, forcing a constant average. The latter forces all heights to have sum two, leaving only axial labels, which cannot give projected zero with signed mass one. In the doubled case the only possible even heights are $C_d$ and $U$. The former work as before. An element of $U$ is an edge midpoint of $C_d$, so a positive representation uses only that midpoint and its two endpoints as heights. The signed masses on the two endpoints must agree, leaving odd signed mass on the midpoint. This contradicts the required even mass on axial labels.

## The third coordinate

The center and axes now contribute 21 and the three two-coordinate planes add at most nine further labels. Split the eight remaining body corners into two tetrahedra by sign product. Every pair of distinct sites in one tetrahedron averages to an axis. We bound each tetrahedron separately.

For $C_d$ the six allowed heights are $C_d\cup U$. Each element of $U$ can occur at only one corner of the tetrahedron, or it would be the height of a forbidden midpoint. Two distinct $C_d$ heights cannot occur at different corners, since their average is in $U$. If two or more sites use $C_d$ they therefore use one common height. All four sites cannot use it, since their average would be the central label of that height. In particular there are at most 24 labels of height in $U$, counting the six signed axes, two tetrahedra and three possible heights. There is no contribution to this count from the center or the two-coordinate corners.

Now fix one of the three edges of the height triangle $C_d$. It contains just three allowed heights, two endpoints and the corresponding midpoint in $U$. Normalize them as $-1,0,1$. The induced four-dimensional ternary configuration contains all eight signed unit vectors, six from the axial labels at the midpoint height and two from central labels at the endpoint heights. Such a configuration has at most sixteen labels. Indeed the affine lattice of the eight signed units is the integer vectors of odd sum, since their differences generate all even-sum vectors. Adjoining any even-sum vector would put zero, already interior to the cross, in the generated affine lattice. Therefore all further ternary labels have exactly three nonzero coordinates. On each of the four possible supports at most two occur, since two distinct sign lists with equal product have a signed unit midpoint. Summing over the three height edges counts each endpoint label twice and each midpoint label once. Adding the 24 bound on midpoints gives at most $(3\cdot16+24)/2=36$ in total.

For $C_s$ write an allowed height as $(2a,2b)$ and record the triple $(1-a-b,a,b)$. There are ten triples with first entry nonnegative, the last two at least $-1$ and sum one. Take the sum $(2-x-y,x,y)$ of two triples at distinct corners of one tetrahedron. It describes their midpoint at an axis, with height $(x,y)$. It must have at least two positive entries. Otherwise it equals or hides an axial vertex by combining it with the other two axial vertices. Also the midpoint of this point and the height-zero label at the opposite axis gives height $(x/2,y/2)$ over zero. If $\min(x,y)\le-2$ and $|x-y|\ge4$, this point equals or hides one of $(1,-1),(-1,1)$. For example at $y\le-2$ and $x-y\ge4$, the negative displacement from $(1,-1)$ lies in the cone generated by $(-2,0),(1,1)$.

The [ten-height check](cross42.py) first verifies that equal triples cannot be on different corners. It then checks all 1,024 subsets of the ten possibilities. Connect any two triples failing the two tests. Every connected component must occupy a single corner, so it has at most four members with no three collinear. No set of six or more survives. This only uses necessary conditions and does not require solving the assignment to corners. The [output](cross42.log) gives the counts. Thus the shifted bound is $21+9+2\cdot5=40$.

~~~sh
set -eo pipefail
env -u PYTHONPATH python3 -B cross42.py | diff - cross42.log
~~~

## Where the argument stops

The 42-point cube family of [the classification](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/plane/CLASSIFICATION.md) has three labels over each of the six signed axes and the eight body corners, but no central labels. Thus the conclusion of 40 would be false if one dropped only the central hypothesis. In the other direction a rational five-dimensional set need not come with three independent ternary readings. The argument restricts potential 43-point sets whenever this local pattern occurs, but does not force the pattern to occur.
