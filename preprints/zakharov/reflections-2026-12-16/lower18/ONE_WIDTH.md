# A reciprocal-width inequality for an overrun

This gives further restrictions on the [remaining one-width case](DOUBLED_SQUARE.md). As there, the outer populations sum to at least thirteen and eight labels are in the middle. Normalize a width-one reading $x$ on the middle labels. Write $T_0,T_1$ for their convex hulls at $x=0,1$, respectively. Each is a trapezoid, possibly a parallelogram, by the four-point plane cap and the unit condition on coplanar quartets. At least one cross sum leaves $[0,2]$ by the [overrun theorem](../lower17/MIDDLE_EIGHT.md). Reverse $x$ to take this sum at $-k$, $k\ge1$.

Complete $x$ to section coordinates $x,y,z$ in the generated lattice. The planar section $D$ at $x=0$ of the middle section contains $T_0$ and

$$
 \frac{(q,r)+kT_1}{k+2},
$$

where $(q,r)$ are the other coordinates of the cross sum and we identify both planes with their $(y,z)$ coordinates. This follows by combining the two outer points with weight $k$ on $T_1$. The section $D$ is hollow in the full planar lattice since the middle section extends to both sides of $x=0$. All four corners of $T_0$ remain extreme in $D$.

## If the overrun trapezoid is a square

By a square here we mean an affine unimodular image of the unit square. Use the unit square as $T_0$. For **every** compact convex $D$ retaining those four extreme points, its two coordinate widths $W_y,W_z$ satisfy

$$
 (W_y-1)(W_z-1)<1,\qquad
 \frac1{W_y}+\frac1{W_z}>1.
$$

To prove this, let $a_0,a_1$ be the excursions left and right of the square, $b_0,b_1$ those below and above. For horizontal excursions of positive size take an extremizing point at height $\lambda_{i0}\in(0,1)$, and set $\lambda_{i1}=1-\lambda_{i0}$. If its height were outside that open interval it would hide a square corner. Similarly use $\mu_{0j}\in(0,1)$ for the first coordinate of a vertical extremizer, $\mu_{1j}=1-\mu_{0j}$. On zero excursions take both numbers to be $1/2$.

For every $i,j$, one has $a_i b_j<\lambda_{ij}\mu_{ij}$. Indeed reflect to the lower left corner. If $a_0 b_0\ge\lambda_{00}\mu_{00}$, the segment between the extremizers $(-a_0,\lambda_{00})$ and $(\mu_{00},-b_0)$ meets the closed negative quadrant, violating extremality. This also excludes passage through the corner itself. For zero excursions the strict inequality is automatic. Put $A=a_0+a_1$, $B=b_0+b_1$. If both are positive, Cauchy–Schwarz gives

$$
 AB=\sum_{ij}a_i b_j
 <\sum_{ij}\sqrt{a_i\lambda_{ij}}\sqrt{b_j\mu_{ij}}
 \le\sqrt{AB}.
$$

Thus $AB<1$ as claimed. The constant is sharp by centered diamonds with both widths approaching two from below, adjoining the unit square by convex hull.

Let $M,N$ denote the widths of $T_1$ in these axes and put $\sigma=k/(k+2)$. We obtain

$$
 M,N\ge2,\qquad \frac1M+\frac1N>\sigma .
$$

The lower bounds follow since width one on both trapezoids can be aligned by adding an integral multiple of $x$ to the coordinate, contradicting the [doubled-square theorem](DOUBLED_SQUARE.md). The reciprocal inequality follows from the inclusion above. In particular

* $k\ge4$ forces one of $M,N$ to be 2.
* $k\ge10$ forces $M=N=2$.

The same argument handles *all* sums at $-k$ simultaneously. If their other-coordinate spans are $U,V$, replace $M,N$ by $M+U/k,N+V/k$.

## If the overrun trapezoid is not a square

Choose the integral primitive coordinate $y$ constant along its parallel edges and translate the lower edge to $y=0$. Their vertical lengths $h,H$ are positive integers. They are one lattice level apart. Indeed at an intermediate integral level strict interpolation would give an interval of length greater than one and thus an interior lattice point unless both lengths are one. In that exceptional parallelogram case hollowness requires both end coordinates of the interval at every integral level to be integers. Then the two nonvertical edges each have an interior lattice point whose separation vector to its counterpart on the other edge is primitive. The interval endpoints at level one force the sloping edge vector to be divisible by the level distance. Consequently this is a rectangle up to an integral shear with vertical width one. Exchange the axes. Thus in all cases we can put the parallel edges at $y=0,1$, lower endpoints both $z=0$, and $h\le H$. The nonsquare hypothesis means $H\ge2$.

The $y$ coordinate in $D$ cannot exceed 1. An overrun would make the interior lattice point on the edge of length $H$ interior to $D$. Similarly, if $h\ge2$ there is no negative $y$ either. Denote the $y$ width of $T_1$ by $M$, necessarily at least two. If $h\ge2$, then $kM\le k+2$, so $k\le2$.

For $h=1$, write the negative excursion of $(q,r)+kT_1$ as $u\ge0$, and let $e$ be the vertical width on the minimizing face of $T_1$ (zero for a single vertex). If $u>0$, combine the two outer points, $k$ copies of a minimizing vertex of $T_1$ and $u$ copies on the long edge of $T_0$. The resulting average is at $x=y=0$ and strictly between heights 0 and 1. The two extreme numerators are integers differing by $ke+uH$ and both strictly between 0 and $2+k+u$. This gives

$$
 kM\le k+2+u,\qquad ke+u(H-1)\le k\quad (u>0).
$$

Thus $M\le 2+2/k$ for any $k$. At $k\ge3$ one must have $M=2$, $u\ge k-2$, $e=0$. At $k\ge5$ this also forces $H=2$.

**Consequence for distant overruns.** At $k\ge10$ the overrun trapezoid has vertical edge lengths $(1,1)$ or $(1,2)$ one level apart. In the first case the opposite trapezoid lies, up to translation, in the nine sites of a $2$ by $2$ square. In the other case it occupies three levels in the transverse coordinate, with a single label on its minimizing level. These are necessary conditions. The case of a single width-one direction remains open.

## Reduction to four templates for every $k\ge10$

In fact both alternatives above give finite lists of middle configurations, with no search over $k$. The [small enumeration](distant.py) lists strictly convex trapezoids on the stated grids, checking parallel opposite edges by determinant. Its [output](distant.log) is reproduced by running `python3 -B distant.py`.

For the square, the opposite trapezoid lies in the grid $\{0,1,2\}^2$ after translating its level by an integral shear in $x$. It spans both full widths. Up to reflecting the axes and interchanging them there are five possible trapezoids. This action can preserve the unit square at level zero by translating the second level independently. Three of the five have two vertices each in columns 0 and 2. In the scaled translate in $D$ these columns have separation $2\sigma>1$. Each has a vertical segment of length at least $\sigma$. One column must be strictly outside the unit square's horizontal range, say on the left after reflection. Both its heights must be in $(0,1)$. Thus in the original integral coordinates it spans exactly one level. Reflect vertically if necessary so that the left column starts at zero. The right column reaches level 2, so its translated top exceeds height $2\sigma>1$. Its horizontal coordinate is therefore strictly between zero and one. On joining the tops, the height above horizontal coordinate zero exceeds

$$
 \sigma+\frac{2\sigma-1}{2}>1.
$$

This would hide a corner. The two remaining possibilities for $T_1$ are

$$
 \{(0,0),(0,1),(1,2),(2,2)\},\qquad
 \{(0,1),(1,0),(1,2),(2,1)\}.
$$

For the nonsquare, normalize the unique minimizing vertex of $T_1$ to $(0,0)$ by a shear in $x$. Now $T_0$ has edges from heights 0 to 1 and 0 to 2 at $y=0,1$. Take a sum $(-k,-u,r)$ with $k-2\le u\le k$. The same endpoint argument gives $1\le r\le k+1-u\le3$. For any other vertex $(j,z)$ of $T_1$, we have $j=1,2$. Along the segment in the scaled translate from the minimizing vertex to this one, $y=0$ occurs at parameter $u/(kj)$. Its height is strictly between zero and one, giving

$$
 0<jr+uz<j(k+2).
$$

The point cannot coincide with a corner because it is a convex combination involving outer labels. Since $k\ge10$, $1\le r\le3$ and $u\ge k-2$, these inequalities force $0\le z\le j$. Thus the opposite trapezoid lies in the six sites of the triangle $0\le z\le y\le2$. The replay finds three trapezoids containing $(0,0)$. Two are equivalent by the reflection $z\mapsto1+y-x-z$ preserving $T_0$. Representatives are

$$
 \{(0,0),(1,0),(1,1),(2,1)\},\qquad
 \{(0,0),(1,0),(2,1),(2,2)\}.
$$

Consequently all overruns of ten or more in the sum coordinate reduce to these four templates. The outer layers remain unrestricted apart from the necessary conditions above. This gives no claim that any template actually extends to 21 labels.

If we forget which side overran, only **three middle configurations** remain. The first nonsquare template equals the first square template up to
$(x',y',z')=(1-x,\,y-z+1-x,\,2-x-z)$.
This is an affine lattice automorphism of determinant of absolute value one, mapping the second level to a unit square and the first to the listed trapezoid.
