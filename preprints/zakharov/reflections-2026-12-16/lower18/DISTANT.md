# All one-width overruns have size at most nine

**Proposed theorem.** Suppose a rational unit configuration as in the [one-width note](ONE_WIDTH.md) has at least 21 labels. For every integral affine reading $x$ on the section lattice taking values 0, 1 on the middle eight, every cross sum has $-9\le x_a+x_b\le11$. This is a written proof with a small exact enumeration, without Lean verification.

By heredity retain 13 outer labels, keeping a cross pair attaining a hypothesized overrun of ten or more. All section coordinates may be chosen in the generated lattice of this restricted configuration. The reading still takes both consecutive values, and its cross sums are unchanged. Use the [four oriented templates](ONE_WIDTH.md) for the overrun side. In the nonsquare orientation the first model $U$ has levels

$$
 U_0=\{(0,0),(0,1),(1,0),(1,2)\},\qquad
 U_1=\{(0,0),(1,0),(1,1),(2,1)\}
$$

at $x=0,1$ in the $(y,z)$ plane. The square paired with a second trapezoid of unequal edge lengths is the same $U$ with levels reversed. The other two possibilities are the square paired with a diamond, or a pair of nonsquare trapezoids $V$ described below.

## Excluding the diamond

Of the three unoriented templates from [the preceding note](ONE_WIDTH.md), first take the unit square at $x=0$ and the diamond with center $(1,1)$ at $x=1$. The cross sum $(-k,q,r)$ has $k\ge10$. Put $n=k+2$. The section at $x=0$ contains a diamond with center $((q+k)/n,(r+k)/n)$ and coordinate radius $k/n$. Its center coordinates must be in $(0,1)$, since the diamond's horizontal and vertical diameters are longer than one and must not hide corners. Its nearest unit-square corner is strictly outside the diamond. Indeed even a corner coinciding with a diamond vertex is already an average involving outer labels. Hence

$$
 |q+k-n/2|+|r+k-n/2|<2.
$$

In particular $2<q+k,r+k<k$. At $x=-1$ the middle section contains the translate of the open square

$$
 (q,r)/k+(1-2/k)(0,1)^2,
$$

by mixing the unit square at zero with the cross midpoint. This open square contains $(0,0)$ by the strict bounds above. The resulting lattice point is interior to the whole middle section, an impossibility.

## Triangular coordinates on the remaining templates

Normalize the other two templates as $U$ above or $V$ with $V_0=U_0$ and

$$
 V_1=\{(0,0),(1,0),(2,1),(2,2)\}.
$$

For point coordinates take the three readings

$$
 Z=z,\qquad F=1+y-x-z,\qquad G=1+x-y .
$$

Their sum is 2. All eight labels project into their nonnegative triangle. For a cross sum $S=(p,q,r)$ use $Z=r$, $F=2+q-p-r$, $G=2+p-q$, so $Z+F+G=4$.

For both templates, any cross sum with $p\ge4$ satisfies $Z,F,G\ge0$.

* For $V$ apply the symmetry $(x,y,z)\mapsto(1-x,1-y+z,z)$, which interchanges $F,G$. It suffices to consider $p=-h\le-2$. At $x=0$ the section cannot pass $y=1$ by the lattice point interior to the long edge. Combining the sum with $h$ copies at $y=2$ gives $q\le 2-h\le0$, so $G\ge0$. Combining with $h$ copies at $(y,z)=(0,0)$ shows $r>0$ or else the origin is hidden. For $F$, reflect the $x=0$ trapezoid by $z\mapsto1+y-z$. On this plane the same combination gives height $F/(h+2)$ since the point at $x=1,y=z=0$ has $F=0$. Thus $F>0$ too.
* For $U$ use $(Z,F)$ as coordinates in the section at $x=1$. Its original labels form the unit square. Put $h=p-2\ge2$. The section contains $(Z,F)/(h+2)$ translated by $h/(h+2)$ times the trapezoid with vertices $(0,1),(1,0),(0,2),(2,0)$. If $Z\le0$ then the two points in its left column require $0<F+h$ and $F+2h<h+2$, or $F=1-h$. By symmetry $Z=1-h$. Now the midpoint of its inner edge has both numerators $1-h/2\le0$, impossible. Thus $Z,F$ are positive. If their sum were at least four, the outer edge would have coordinate sum at least two throughout after scaling. To preserve the upper right corner, the entire edge would need one coordinate strictly below one throughout. Indeed the two open conditions are then disjoint and the edge connected. But each coordinate reaches at least $(1+2h)/(h+2)>1$. Thus $Z+F\le3$, proving the claim.

## A distant overrun on the nonsquare side forces the entire triangle

Suppose a sum on either template has $p=-k\le-10$. The [nonsquare estimates](ONE_WIDTH.md) give a representation $S_0=(-k,-u,r_0)$ with $k-2\le u\le k$ and

$$
 1\le r_0\le 1+k-u\le3,\qquad 1\le F(S_0)\le3.
$$

At the lattice point $(0,1,1)$ in the interior of the long edge, a support of the middle section must contain the full edge. Its restriction to $x=0$ is nonconstant since that section has points on both sides in $x$. The resulting inequality is $y\le1+c x$. Testing on the opposite trapezoid and on $S_0/2$ gives

$$
 1\le c\le (2+u)/k\le1+2/k.
$$

There is also a strict exposing support at $(0,0,0)$. Its inequality can be written $z+\alpha x+\beta y\ge0$, since the height coefficient must be positive by the other endpoint there. Testing on $(1,0,0)$ and $(0,1,0)$ gives $\alpha,\beta\ge0$ and testing on $S_0/2$ gives $k\alpha+u\beta\le3$. Exactly the same argument in coordinate $F$ in place of $z$ applies at $(0,0,1)$ using $(1,0,0)$ and $(0,1,2)$.

The two supports give the common bound

$$
 Z,F\ \ge -3\max(0,p/k,q/u).
$$

For $p\le3$ we have $q\le2+cp<3+p$, whence $G\ge0$. The following details verify the other coordinates even at $k=10$.

* For $p\le1$, $q\le3$. If $u=k$ then $3q/u<1$. If $u=k-1$ the two test heights $Z(S_0),F(S_0)$ are at most two, improving the numerator three in the bound to two. If $u=k-2$ and $q\le2$ the displayed bound suffices. These cases give $Z,F>-1$ and hence nonnegativity by integrality. In the remaining case $p=1,q=3,u=k-2$, both sums have $G=0$. Interpolate their midpoints to $x=0$, giving height $(kZ+Z(S_0))/(2(k+1))$ over $y=1$. A negative $Z$ would hide the lower endpoint there. The same argument in reflected height $F$ excludes negative $F$.
* For $p=2$ in $U$, at least one of $Z,F$ equals 1, by the unit-square corner test. If the other is negative then $q=Z+F\le0$ and the bound excludes it. In $V$, use the symmetry exchanging $F,G$. The reflected sum has $p'=0$. Its midpoint cannot pass $y'=1$. Indeed the four labels of the reflected $x'=0$ trapezoid and the two outer labels producing this sum are a unit subset. The long-edge midpoint is in their affine lattice since the trapezoid contains two lattice unit steps. Passing $y'=1$ would make that midpoint interior to this subset's middle section, hence interior to its hull. Thus $F=G'\ge0$. If $Z<0$, consider the original $V_1$ vertex $(y,z)=(1,0)$, incident to $z\ge0$ and $z\ge y-1$. A sum with $Z\le q-2$ would hide it. Hence $q<Z+2\le1$, again excluded by the bound.
* For $p=3$ in $U$, repeat the square argument with $h=1$. A nonpositive coordinate forces the other to be zero and conversely, so either both are zero or both positive with sum at most three. At equality of an endpoint coordinate to one the same strict corner test applies. In $V$ reverse the levels to obtain $p'=-1$. We have $q'\le1$ since the section at $x'=0$ cannot pass $y'=1$. If $q'\le0$ the preceding negative-side test for $V$ applies. When $q'=1$, combine the sum with the opposite vertex at $(y',z')=(2,1)$. This average lies over $y'=1$, and $Z'\le-1$ would hide the lower endpoint. Likewise $(2,2)$ has $F'=0$, so $F'<0$ would hide the reflected endpoint. Thus all coordinates are nonnegative.

Together with the case $p\ge4$ this puts the entire middle section over the triangle, contradicting the [whole-triangle exclusion](../lower17/MISSING_CORNERS.md). No distant overrun on the nonsquare side is possible. In $V$ the symmetry excludes both sides. Thus only $U$ with a distant sum on its square side remains.

## Where an exceptional cross sum would have to occur

For the surviving orientation, suppose $p_0\ge12$ and write $S_0$ in $(p,Z,F)$ coordinates. The square argument gives $(Z_0,F_0)\in\{(1,1),(1,2),(2,1)\}$. The following weaker restriction holds for **any** other sum $S$ outside the triangle.

$$
 p\in\{1,2\},\qquad \{Z,F\}\cap\{0,1,2\}\ne\varnothing.
$$

First, the square argument extends to $p=3$. With $h=1$, $Z\le0$ implies $F=0$ and conversely, so both zero are allowed but neither can be negative. For $Z+F\ge4$ and both positive, each coordinate still reaches at least one along the outer edge, a contradiction as before.

At $p=2$, a midpoint over the unit square section must have at least one of $Z,F$ equal to 1 by the corner test. At $p=1$, combine with the distant sum to reach the same section. With $h=p_0-2$, the resulting coordinates are

$$
 \left(\frac{hZ+Z_0}{2(h+1)},\frac{hF+F_0}{2(h+1)}\right).
$$

At least one coordinate is strictly between zero and one by the corner test. For that coordinate the corresponding integer $Z$ or $F$ must be in $\{0,1,2\}$.

For $p\le0$, combine $S$ with $-p$ copies from the opposite trapezoid, as in the $V$ argument. At $p=0$ use the same six-label subset argument for the long edge as in the case $p=2$ of $V$. This gives $G\ge0$ and, if $q\le0$, both $Z,F>0$. For $q>0$ we have $p=-1$ or 0. If $Z<0$, then $F=2+q-p-Z\ge4$. Interpolating with $S_0$ to $x=1$ gives the two coordinates

$$
 \frac{h(Z,F)+(2-p)(Z_0,F_0)}{2(h+2-p)}.
$$

The first is negative and the second exceeds one, a contradiction. The same holds with $Z,F$ exchanged.

### Bounding the opposite excursion

Suppose a sum has $p=-k\le-6$. The estimates for the nonsquare side used in the [one-width note](ONE_WIDTH.md) still apply, since they needed $k\ge5$ for the given trapezoid. Thus $u\ge k-2$, $Z,F$ of that sum are at most three and the same three supports apply. For a sum with $p=1,2$, the support $q\le2+c p$ ensures $G\ge0$. If $Z$ or $F$ is negative the other is at most two at $p=1$ and equals one at $p=2$. Since $q=Z+F-2+p$, either case gives $q\le0$. The exposing supports now give $Z,F>-1$, since $k\alpha+u\beta<3$ by strict exposure, $k\ge6$ and $p\le2$. This excludes every possible exception, again contradicting the whole-triangle result. We conclude that every cross sum has $p\ge-5$.

### A finite count even though the largest sum is unbounded

Reverse the two outer layers if necessary to have $n=4,5,6$ on $A$ and $13-n\ge7$ on $B$. Use spatial coordinates $(x,Z,F)$, writing $p,Z,F$ also for their sums. A shear by $t-1$ places the minimum $x$ on $A$ at zero, so the minimum on $B$ is at least $-5$. Write

$$
 T=\{(1,1),(1,2),(2,1)\}.
$$

At any fixed $a\in A$, some $b\in B$ has $p\le3$, since otherwise $B$ would project into three sites of capacity two. Applying this at the largest $x$ of $A$ gives $\max_A x\le8$. Since some sum is at least twelve, $\max_B x\ge4$. Shear $Z,F$ to make their values zero at that maximizing label. All $A$ projections now belong to $T$. At least two sites are occupied by the line cap. Every label of $B$ with $x\ge4$ projects to $(0,0)$, since a nonzero translate of $T$ intersects $T$ in at most one site.

Enumerate all subsets for $A$ in $\{0,\ldots,8\}\times T$ with minimum level zero and at most two copies of each projected site. The width is at least one since the size exceeds three. For $B$ the remaining $x$ values are in $[-5,3]$. Impose the following necessary conditions for each pair.

| Sum $p$ | Allowed sums $(Z,F)$ used in the count |
|---|---|
| $p\ge4$ | $T$ |
| $3$ | $T$ or $(0,0)$ |
| $2$ | At least one coordinate equals 1 |
| $1$ | At least one coordinate belongs to $\{0,1,2\}$ |
| $p\le0$ | Nonnegative coordinates of sum at most four. If one vanishes then $2-p<Z+F<4-2p$. |

The final strict inequalities follow by combining the two outer labels with $-p$ copies of the $U_1$ vertex having $Z=F=0$. At $x=0$ the average on an axis must lie strictly within the segment between levels one and two.

If a $B$ coordinate in projection is outside $[-2,3]$, all sums with that label have $p=1$ or 2, since the other levels force both sums into $[0,4]$ and $A$ uses only 1 and 2. This is possible only at width one on $A$ and $x=1$ on that $B$ label. Its other coordinate is fixed by a sum at $p=2$. Use a wildcard for the unknown coordinate, allowing capacity two by the line cap at fixed $x$ and fixed other coordinate.

For each possible projected site bound the population by two and by the number of possible levels, allowing two at the origin and at each wildcard. Enumerate multisets of these projections containing the origin. For each of $Z,F,Z+F$, levels have capacity four within $B$, and on a nine the sum is divisible by three. For endpoint levels $i,j$ on $A,B$, the two populations and the middle population at $(i+j)/2$ sum to at most nine. At nine the sum of $t$ is divisible by three. Ignore labels with a wildcard wherever the tested reading needs its value. This cannot reject an admissible configuration, since reaching nine even without those labels already saturates the capacity.

| Outer sizes | First layers | Enough opposite capacity | Projection pairs | Survivors |
|---|---:|---:|---:|---:|
| 4, 9 | 4,908 | 120 | 36,755 | 0 |
| 5, 8 | 16,176 | 21 | 291 | 0 |
| 6, 7 | 24,704 | 40 | 44 | 0 |

Thus there is no distant overrun in either orientation. The [exact count](remaining.py) uses only Python integer arithmetic. Run `python3 -B remaining.py` and compare the [log](remaining.log). This proves the proposed bound on the cross sums. It does not bound the other two coordinates in the short-overrun case or exclude all single-width middle eights.
