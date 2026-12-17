# Every middle-eight projection must overrun

**Proposed theorem.** Let a rational unit configuration of dimension at most four have three equally spaced parallel layers $A,X,B$ of total size at least 21, with $|X|=8$. Use the affine lattice of the full configuration. The middle layer admits one of the following integral affine readings on $X$.

* A reading of width one, normalized to values 0 and 1.
* A lattice surjection onto the plane of integral coordinates $p_0+p_1+p_2=2$, with $X$ in the triangle $p_i\ge0$. Up to permuting the axes, the populations at the three corners and the midpoints $01,12,20$ are $(1,1,1;1,2,2)$ or $(1,1,2;2,1,1)$.

**Every such reading sends some cross midpoint $(a+b)/2$ outside its interval or triangle.** In particular the whole middle section has neither width one nor such a triangular projection. The conclusion concerns the section lattice inherited from the full configuration. The proof uses [Peng and Wu, Proposition 4.1](https://doi.org/10.5281/zenodo.25061344), the hollow-polytope classifications used there, and a finite [exact replay](middle_eight.py). This is a written and computational argument, without Lean verification.

The [middle-nine reduction](../lower16/MIDDLE_NINE.md) shows why this matters. A triangular lift to 43 labels in dimension five with no side larger than 21 needs two sides of 21 with middle populations eight, and each side has this restriction. No assertion of impossibility is made for those two remaining types of projections.

## Preliminaries

A rational unit configuration forbids on any subset of at least two labels a strictly positive rational average equal to an integer affine combination of the same labels. It follows that every label is a vertex, all subsets are unit, and the hull is hollow in the generated affine lattice. In fact an interior lattice point is a strictly positive rational average of all labels. In dimensions one, two and three the capacities are two, four and nine, respectively. Every coplanar quartet is a trapezoid, allowing a parallelogram. Each nine in dimension three is prismatic. In particular its vector sum equals three times the sum of its three prism corners and is divisible by three in any ambient integral coordinates.

Thus the full configuration has dimension four. Normalize the integral layer coordinate $t$ to $0,1,2$, primitive since adjacent layers occur. Identify the affine lattice with $\mathbb Z^3\times\mathbb Z$ by choosing an integral unit step in $t$. The middle section of the convex hull is
$$
P=\operatorname{conv}\bigl(X\cup\{(a+b)/2:a\in A,b\in B\}\bigr).
$$
It is three-dimensional since $X$ spans three dimensions. An interior point of $P$ is interior to the full hull, since a supporting hyperplane containing the middle section would separate the outer layers. Therefore $P$ and $\operatorname{conv}X$ are hollow in the section lattice. All eight vertices must remain extreme and no cross midpoint may coincide with one of them.

## Why an overrun is necessary

Two simple bounds apply to the whole four-dimensional configuration. Width one implies at most $2\cdot9=18$ labels. A projection into the six integer sites of $2\Delta_2$ by two independent affine readings implies at most 19 labels. Each side contains at most nine and each midpoint at most four, and summing these six counts gives twice the total.

Assume all cross midpoints fit a width-one reading on $X$. Extend the reading integrally across the layers. Add an integral multiple of $t-1$ to make its minimum on $A$ zero. Then it is also nonnegative on $B$, and its two outer maxima sum to at most two. If both maxima are at most one, the width-one bound applies. Otherwise one maximum is zero and the other two. After reversing layers if needed, the configuration projects into $0\le z\le t\le2$, another triangular bound.

Consider triangle readings with all three corners occupied. A missing corner already gives a width-one reading on $X$, so only fully occupied corners are needed in the triangle alternative of the theorem. Assume every cross midpoint fits this triangle. Each site contains at most two labels and each side at most four. If the number of corners counted with multiplicity is $c$, the side sum is $8+c\le12$. This forces the stated two profiles. Shear each extended coordinate $p_i$ independently by an integral multiple of $t-1$ to give minimum zero on $A$, hence nonnegativity on $B$. The new constant outer sums $r,s$ satisfy $r+s=4$. Either outer layer has at least four labels by the nine-point bound, so neither sum vanishes. Equal sums give the triangular bound immediately.

Reverse layers if necessary to take $r=1,s=3$. Retain outer labels with total 13 and let $n=|A|$. Then $4\le n\le6$. The three sites on $A$ have capacity two each. For $i=0,1,2$, write $a_i,x_i,b_i$ for the populations on $p_i=0$ from the three layers. Each middle side has three or four labels. Only one site in the triangle of sum three is interior, so
$$
27\ge\sum_i(a_i+x_i+b_i)\ge2n+11+(13-n-2)=n+22.
$$
At equality on a given hyperplane the nine-point divisibility applied to $t$ forces $a_i\equiv b_i\equiv x_i\pmod3$.

* If $n=5$, every hyperplane has nine and the three $a_i$ are $3,3,4$. Divisibility forces $x_i=a_i$, contradicting the middle sum of at least 11.
* If $n=4$, at most one hyperplane can have fewer than nine. Each $a_i=2$ forces such a deficit since $x_i$ is three or four. The profile $2,2,4$ is excluded immediately. The only other profile is $2,3,3$. The latter two entries force two middle counts of three and hence a middle sum of at most ten.

This proves the overrun assertion whenever a reading exists.

## Why a reading exists

Use the hollow lattice three-polytope classification as in Peng and Wu. Outside the twelve bounded maximal integral models, the middle hull has width one or projects onto a hollow polygon. The latter gives a width-one reading or a lattice projection into $2\Delta_2$. It remains to consider masks on the twelve models.

The replay reads their sites from [ten.json](../nextphase/note/ten.json). It checks full dimension, enumerates supporting planes through noncollinear triples, recovers all lattice points by an integer box scan, checks hollowness and a lattice point interior to each facet, and distinguishes the twelve sets by the spectra of absolute four-point determinants. These tests give twelve inequivalent bounded integral maximal lattice-free models and hence an exhaustion by the twelve-class theorem. Each supplied forbidden block is independently checked against the line and plane tests. Omitting blocks could only enlarge the search.

Increasing-index recursion gives 8,387 masks avoiding these blocks. Enumerating values in $\{0,1,2\}$ on an affine frame determines every candidate integral reading by the adjugate formula. The replay detects 7,895 width-one and 416 additional triangular masks. For the latter three nonnegative forms sum to two, and the cross product of two gradients is primitive, certifying surjectivity. The remaining 76 masks fall into five classes with multiplicities $23,21,1,10,21$. Within each determinant spectrum the replay explicitly matches all eight sites by an integral affine map of determinant $\pm1$. These maps extend across the layers, preserving the necessary conditions.

### Bounding all outer sums using a continuous shell

For one of the five representatives, put $Q=\operatorname{conv}X$ and take its facet forms $f_i\ge0$. For any possible sum $s=a+b$, put $M_i=2f_i(s/2)$.

1. For each vertex $x$, at least one incident facet must have $M_i>0$. Otherwise $x+\epsilon(x-s/2)\in Q$ for sufficiently small positive $\epsilon$. This hides the vertex, or $s/2=x$, both forbidden.
2. For an integer point $y$, write $V_i=f_i(y)$. If $V_i>\lambda M_i$ for all $i$ and some $0<\lambda<1/2$, then $(y-\lambda s)/(1-2\lambda)$ lies inside $Q$, making $y$ interior to $P$. Eliminating $\lambda$ gives this open forbidden region in $s$.
$$
 M_i<0\ (V_i=0),\qquad M_i<2V_i\ (V_i<0),\qquad
 V_j M_i<V_i M_j\ (V_i<0<V_j).
$$
Indeed negative $V_i$ give lower bounds $V_i/M_i$ on $\lambda$, and the last inequalities put them below every upper bound from positive $V_j$.

Take the rectangular box from $2\min X-8$ to $2\max X+8$ coordinatewise. The replay covers its six **real** faces by regions from step 1 with strict negative values and $2$ using integer points between $\min X-2$ and $\max X+2$. Each subrectangle is certified by maximizing each affine inequality over its corners, requiring one common region for the whole subrectangle. Otherwise bisect the longest edge and repeat. All subdivisions use exact dyadic coordinates. This excludes sums beyond the box as well. The segment from twice the average of $X$ to any such sum would hit the shell at a point whose half still belongs to $P$, with the same hollow and vertex constraints.

Scan integer sums inside the box using $1$ and $2$. Also discard any sum $s$ for which $s/2$ lies on a line through distinct $x,x'\in X$ but $s\ne x+x'$. The quartet $a,x,x',b$ would be coplanar and the trapezoid condition across levels $0,1,1,2$ forces precisely that equality.

### Searching the outer sets

By heredity it suffices to take outer populations $(4,9),(5,8),(6,7)$, up to reversal. An integral shear by $t-1$ in the three spatial coordinates places the lexicographic minimum of $A$ at zero. Thus $B\subset S$, where $S$ denotes the surviving sums. Every other $a$ is a lexicographically positive difference of elements of $S$. Its possible neighbors are $S\cap(S-a)$. Enumerate increasing lists of differences, intersecting these neighbor sets and pruning whenever fewer than $|B|$ sites remain. Test each possible $B$ within the final intersection. Require the outer incidence tests and divisibility of the sum for a nine.

Finally take plane normals $f$ through every noncollinear triple in any one layer. For each level $u$ on $A$ and $v$ on $B$ test the hyperplane $2f=(2-t)u+tv$. It has at most nine labels, and at nine their coordinate sums, including $t$, are divisible by three.

| Class | Shell leaves | Maximum depth | Sums | Outer pairs before hyperplane test | Surviving |
|---|---:|---:|---:|---:|---:|
| 1 | 70 | 9 | 50 | 0 | 0 |
| 2 | 64 | 8 | 66 | 228 | 0 |
| 3 | 12 | 3 | 31 | 0 | 0 |
| 4 | 47 | 7 | 52 | 1 | 0 |
| 5 | 80 | 11 | 56 | 0 | 0 |

Thus no exception remains.

### Replay

Use Python 3.10+ and 64-bit NumPy with assertions enabled.

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B middle_eight.py ../nextphase/note/ten.json
~~~

Array calculations are integral. Input coordinates have absolute value at most six. Thus cross products of differences have components bounded by 288, facet constants by 5,184, and every tested $V_i$ by 15,552. Shell inequalities have coefficients below $2^{29}$ and dyadic coordinates and widths are scaled by at most $2^{12}$ from magnitudes at most 32. Their evaluated sums stay below $2^{50}$. Frame adjugates have entries at most 288 and all frame operations stay below $2^{30}$. The outer-set search uses arbitrary-precision Python integers.
