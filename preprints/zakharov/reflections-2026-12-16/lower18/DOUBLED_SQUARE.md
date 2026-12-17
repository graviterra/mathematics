# Two independent unit widths force at most twenty labels

**Proposed theorem.** In a rational unit configuration in dimension at most four with three equally spaced layers $A,X,B$, suppose $|X|=8$. If two independent integral affine functions on the middle section lattice each have width one on $X$, there are at most twenty labels in all.

The two widths are required only on the eight labels. Cross midpoints may leave both intervals by arbitrary amounts. The argument below uses a written proof and an exact integer enumeration. It has not been formalized in Lean.

This excludes a class of potential 43-label triangular lifts from the [middle-nine reduction](../lower16/MIDDLE_NINE.md). In conjunction with the [middle-eight projection argument](../lower17/MIDDLE_EIGHT.md), each of the two required middle eights for a 43-label lift with sides of at most 21 must have at most one width-one direction. The case of a single such direction and the case of a triangular projection with no such direction remain open.

## The square and its heights

Use the unit-configuration consequences in the [middle-eight argument](../lower17/MIDDLE_EIGHT.md). Every subset is unit. Every label is a vertex. The hull of each subset is hollow in its own generated affine lattice. The caps in dimensions one, two, three are 2, 4, 9. In a nine of dimension three, every integral affine coordinate sums to a multiple of three by the prism theorem of [Peng and Wu, Proposition 4.1](https://doi.org/10.5281/zenodo.25061344).

Suppose the size is at least 21 and retain 13 outer labels. Reversing layers if needed gives outer sizes $(n,13-n)$ with $n=4,5,6$. Work in the generated lattice of this subset. The normalized layer coordinate $t$ takes values $0,1,2$. The middle layer spans dimension three by the plane cap. Normalize the readings $x,y$ to take values 0 and 1. Each of their four joint sites contains exactly two labels by the line cap. In particular the map on the section lattice surjects onto the full square lattice. Complete it with an integral coordinate $z$ using a primitive generator of its kernel. Extend the coordinates to all layers by an integral step in $t$.

At projected site $ij$ the middle pair has heights $l_{ij},l_{ij}+h_{ij}$ for integral $h_{ij}>0$. Let $C$ be the unique bilinear interpolant, allowing affine terms, with values $l_{ij}+h_{ij}/2$ at these four sites. Denote a cross sum by $(p,q,s)=a+b$ in the three spatial coordinates. Its half belongs to the middle section $P$. This section is hollow in the section lattice, since its interior is interior to the full hull. Whenever the projection of a corner is interior to the projection of $P$, the corresponding height difference is one. Indeed a support at an interior point of that vertical segment would have to be vertical, inducing a support in projection.

## Rigidity of the noncentral cross sums

Call a sum noncentral if $p\ne1$ and $q\ne1$. We show that either the centers are affine or every noncentral sum satisfies

$$
 p\in\{0,2\}\ \text{or}\ q\in\{0,2\},\qquad
 s=2C(p/2,q/2).
$$

**Two coordinates outside.** Reflect the axes to write $p=-k,q=-m$ with $k,m\ge1$. The site 00 is interior in projection, hence $h_{00}=1$. Shear $z$ by an integral affine function of $x,y$ to set $l_{00}=l_{10}=l_{01}=0$. Combine $a,b$ with $k$ copies at 10 and $m$ copies at 01. The average is over 00. Taking lower or upper endpoints, both averages must be strictly between heights 0 and 1 by vertex extremality. Therefore

$$
 0<s,\qquad s+kh_{10}+mh_{01}<2+k+m .
$$

Integrality forces $s=h_{10}=h_{01}=1$. Replace one copy each at 10 and 01 by a single copy at 11. The same strict inequalities give $l_{11}=0$ and $h_{11}=1$. The centers are affine.

**At a corner.** Reflect to take $p=q=0$, and translate the lower endpoint there to height zero. The four labels consisting of the pair and $a,b$ are planar. Strict extremality gives $0<s<2h_{00}$. If $s\ne h_{00}$ then either $s$ or $s-h_{00}$ is strictly within the middle segment and represents a point of the four-label affine lattice, a contradiction. This gives the asserted center equation.

**On an extended side.** Take $p=-k<0,q=0$. Restrict to the six labels $a,b$ and the two pairs at 00 and 10. Shear $z$ to set $l_{00}=l_{10}=0$. Shears by $t-1$ can normalize $a$ to spatial zero, so $b=(-k,0,s)$. In the generated lattice of these six labels the vertical step is $d=\gcd(h_{00},h_{10},s)$, since the lower middle endpoints and $a$ generate the other two unit steps. The interior of the 00 segment is interior to the six-label hull in its affine span. Indeed in $(x,t)$ the projection $(0,1)$ lies strictly inside the triangle with vertices $(0,0),(-k,2),(1,1)$, and a support through the segment would descend to that plane. Thus $h_{00}=d$ by hollowness. Combining $a,b$ with $k$ copies at 10 gives

$$
 0<s,\qquad s+kh_{10}<(2+k)d.
$$

All terms are multiples of $d$, so $s=h_{10}=d$. This proves the center equation, including extrapolation beyond the square.

**A forbidden corner.** Suppose there are sums $(-k,0,s)$ and $(0,-m,s')$ with $k,m\ge2$. Then 00 is interior to the projection, whence $h_{00}=1$. Normalize the three lower heights at 00, 10 and 01 to zero. The extended-side result gives $s=s'=h_{10}=h_{01}=1$. Combine $m$ copies of the first sum, $k$ copies of the second, and $km$ copies of a label at 11. The average of all $2m+2k+km$ labels is over 00. Therefore

$$
 0<m+k+km l_{11},\qquad
 m+k+km(l_{11}+h_{11})<2m+2k+km.
$$

Since $k+m\le km$, this forces $l_{11}=0$ and $h_{11}=1$. Again the centers are affine. The test applies after any reflection.

## Turning the height equation into a finite problem

If $C$ is affine, use $z-C(x,y)$ for a third independent coordinate. For every cross sum, either $p=1$, $q=1$, or the two third coordinates sum to zero. This is exactly the cross-intersection condition ruled out by the [cube counting lemma](CUBE.md). That counting argument needs only the coordinate caps, so the shear need not be integral.

In the other case write $C(x,y)=c+dx+ey+gxy$ with $g\ne0$. Use coordinates $P=(x_a,y_a)$ on $A$ and $Q=(1-x_b,1-y_b)$ on the reflected second layer $B'$. Then $(p,q)=(1,1)+P-Q$. Call $P,Q$ neighbors if both coordinates differ. At least one difference then has absolute value 1 by the rigidity result. Expanding the height equation and absorbing its constant and linear terms into the heights gives

$$
 H_a+K_b=(P_x-Q_x)(P_y-Q_y) .
$$

Here $H,K$ are each nonzero multiples of the original heights plus affine functions of the planar coordinates. For example, subtract $2c+d+e+g/2+(d+g/2)(P_x-Q_x)+(e+g/2)(P_y-Q_y)$ from $s$ and multiply by $2/g$, distributing constants arbitrarily. Each layer is still in independent affine coordinates.

The following necessary conditions are independent of coordinate magnitudes.

1. A single level occurs at most four times in a layer and a joint site at most twice. Among the neighbors of a given label no site repeats and a given level occurs at most twice, because with one coordinate fixed the height equation is affine in the other coordinate.
2. Two distinct labels have at most four common neighbors. When there is a common neighbor their own projections are distinct by the preceding condition. Subtracting their equations puts the common projections on a line, hence the labels in a plane. If the two share an $x$ coordinate, all common neighbors share an $x$ coordinate too, and there are at most two. The same holds for $y$. If there are more than two common neighbors, they must be pairwise distinct in each coordinate. Indeed a line with two distinct points sharing a coordinate fixes that coordinate throughout.
3. When two different levels in a coordinate are consecutive integers, take the count $r$ of the first in $A$ and $s$ of the second in $B'$. They lie in a common hyperplane with four middle labels, by interpolation in $t$ through the corresponding unreflected coordinate levels. Thus $r+s\le4$ or the unordered pair is $\{1,4\}$. At equality $r+s=5$ the sum $4+2s$ of $t$ must be divisible by three. Test both orders.

## Enumeration and the last unbounded case

The replay [doubled.py](doubled.py) uses the partition functions of [cube.py](cube.py). Enumerate both coordinate partitions on $A$, identifying equivalent pairs under row and axis permutations. For the opposite layer, sort signatures of equalities to the first-layer levels. Use a wildcard for any absent level. Impose the first two conditions wherever the equalities are specified, then refine the wildcards independently by enumerating all partitions. These checks are necessary only, so skipping some after refinement is harmless.

Each neighbor pair requires a unit difference in at least one of the two coordinates. Branch over these choices subject to condition 3, stopping when all pairs are covered. To avoid duplicating branches, after trying a choice, exclude it in the other branches of the same split. For each coordinate the graph of required adjacencies on distinct levels must be a union of paths. Assign integer positions in order along each such path with an unknown additive offset per component. Try both orientations, fixing the longest path in each coordinate by reflection.

For every edge of the neighbor relation, at least one factor of the height product is now constant. Thus the equations are **linear** in the offsets and heights. Use exact integer elimination, rejecting inconsistency or equality forced between two distinct levels. No bound on offsets is used.

| Sizes | First-layer orbits | Opposite signatures | Refinements | Path covers | Orientations | Linear survivors |
|---|---:|---:|---:|---:|---:|---:|
| 4, 9 | 18 | 2,951 | 14,804 | 159 | 182 | 0 |
| 5, 8 | 40 | 36 | 40 | 49 | 84 | 3 |
| 6, 7 | 117 | 4,210 | 6,136 | 82 | 218 | 0 |

All three survivors have the following same level labels. These are symbols, not physical coordinates.

$$
 A=\{00,01,10,11,22\},\qquad
 B'=\{02,03,12,14,20,21,30,41\}.
$$

In each coordinate, symbols $3,2,4$ occur consecutively in that order up to reflection. Symbols $0,1$ also occur consecutively. After translation and reflection put $3,2,4$ at positions $0,1,2$. The two remaining levels lie together entirely on one side. Move their block toward $0,1,2$ until adjacent. This gives four possibilities in each coordinate, since the pair can be on either side and in either order.

In all sixteen placements, the replay finds a forbidden corner using only boundary equalities from within a block. Such equalities are preserved on undoing the compression. Every distance of at least three between blocks remains at least three in the same direction. Thus every survivor has, after reflection, cross sums $(-k,0,s)$ and $(0,-m,s')$ with $k,m\ge2$. This contradicts $g\ne0$, finishing the proof.

Run from this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B cube.py
python3 -B doubled.py
~~~

The outputs are in [cube.log](cube.log) and [doubled.log](doubled.log).
