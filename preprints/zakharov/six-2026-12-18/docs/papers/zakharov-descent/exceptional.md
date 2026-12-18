# A lattice-width obstruction for the remaining double center

[Descent](README.md) · [The common construction](replacement.md) · [Full corners](full.md) · [The localized theorem](balance.md)

The exceptional pattern left by the common construction has one triple corner of weight one, full corners of total weight $m-1$, and a double center. The [segment argument](full.md#centers-on-segments-and-a-test-for-larger-faces) already excludes a single full corner. We prove another exclusion for arbitrary $m$, allowing different shapes at all the full corners.

**Theorem.** In an admissible exceptional pattern of deficiency zero, the weighted Minkowski mean of the corner polygons has lattice width at least $1+1/m$ in the lattice of signed heights over the center. In particular, **the corner polygons cannot all have width one in a common integral direction** in that lattice.

The lattice in this statement matters. A direction that is integral on every individual corner difference may fail to be integral on a difference involving the center.

## The lattice and its sections

The projected sites are affinely independent corners $v_i$ and their center $q=\sum_i b_i v_i/m$, where each $b_i$ is a positive integer and $\sum_i b_i=m$. The triple corner has weight one, the others carry four labels apiece and $m\ge 2$. Use common rational height coordinates on this support, possible by deficiency zero as in [the full-site argument](full.md#select-a-comparison). Write $A_i$ for the set of two-dimensional heights at corner $i$. Translate the heights by the first center height, so the two center heights are $0,d$.

Choose an anchor $a_i\in A_i$ at each corner. Put
$$
L=\left\langle d,\ \sum_i b_i a_i,\ u-v\ (u,v\in A_i,\ \text{any }i)\right\rangle_{\mathbb Z},\qquad
M=\frac1m\sum_i b_i\,\operatorname{conv} A_i .
$$
The sum of polygons is a Minkowski sum. The lattice $L$ has rank two because the triangle is noncollinear and the coordinates are rational. It gives exactly the signed heights over $q$ on the whole support. Indeed the signed corner totals are $k b_i$ for an integer $k$, by affine independence and the weight-one corner. The center total is $1-km$. Each listed generator is available by varying a signed representation of the first center label.

In coordinates of a basis of $L$, write $L=\mathbb Z^2$. All corner differences are integral, and all vertices of $mM$ are integral. One can also make the individual corner heights integral without changing $M$ or the center heights. Translate each anchor to zero except at the weight-one corner, where it is translated to $\sum_i b_i a_i$. The weighted sum of the translations is zero, so they extend to an affine function of the projection vanishing at $q$.

Set $Q=\operatorname{conv}(M\cup\{0,d\})$. The following consequences of admissibility will be used.

* No center label lies in $M$, since it would equal a convex combination of corner labels with projected mean $q$. Mixing in the center label itself gives a forbidden comparison.
* The interior of $Q$ contains no lattice point. Every interior point can be realized by a positive combination using all labels with projected mean $q$. To see this, fix one such all-positive point and give it a sufficiently small positive weight, representing the residual nearby point by an arbitrary combination in $Q$. A lattice point would therefore agree with a signed representation on the same support.
* A boundary point can also be forbidden. Suppose a lattice point $w$ lies strictly between a center height $c$ and a point $z\in M$. Suppose $z$ is represented with the prescribed corner proportions using two labels of one corner whose difference is a primitive lattice vector parallel to $z-c$. Then $w$ is forbidden. The positive combination uses these two labels and $c$. The signed one starts at $c$ and adds the integer multiple of their difference equal to $w-c$.

Call the last observation the **boundary test**. We will use it on small segments in $M$ obtained by moving one copy of one corner between two labels with vertical difference one. Every interior point of such a segment uses both labels, and the difference is primitive. A corner of weight $b_i$ may always be treated as $b_i$ copies when forming $mM$. A positive combination on those copies simply distributes the total corner mass over the original labels.

## A unit direction

Suppose a primitive integral coordinate $y$ has width one on $M$. Complete it to lattice coordinates $(x,y)$. Each corner polygon has positive integral $y$-width, so every one has width exactly one. They have two rows at consecutive integer levels. No three labels in a corner are collinear by admissibility, so each full corner has two labels on each row, at integral horizontal distance at least one. The triangle has two labels on one row and one on the other. Reflect $y$ if necessary to put its two labels on the lower row. In the following argument we translate by integral vectors and use integral shears or reflections, keeping the lattice unchanged. We denote the center heights by $c_0,c_1$ after these changes.

At any integer level strictly between the extreme levels of $Q$, its horizontal section has no integer strictly between its endpoints. This follows because such a point is interior to $Q$. Consequently a section of length at least one there is exactly a unit interval with integer endpoints.

### Case 1. An integer level crosses the interior of $M$

Move this level to zero. The levels of $M$ range from $-h/m$ to $(m-h)/m$ for $1\le h\le m-1$. At level zero choose the lower row of the triangle, the upper row of any $h$ full copies, and the lower row of the other full copies. The horizontal interval from these choices has length at least one. Thus every such interval and the whole section of $Q$ coincide, say with $[0,1]$. Every selected row has length exactly one. A center at level zero would be in $M$, which is impossible.

If $h<m-1$, both rows of each full copy have length one. Swapping one upper and one lower selection does not change the left endpoint. Thus the displacements of the left endpoints from lower to upper row are identical across the full copies. An integral shear makes all these displacements zero. Keeping the triangle on its lower row and moving just one full copy gives the same interval $[0,1]$ at levels $1/m$ and $-1/m$. A center outside the vertical strip $0\le x\le1$ would extend the section at zero by mixing it with the opposite level. A center on either edge of the strip violates the boundary test at $(0,0)$ or $(1,0)$, using the vertical segment in $M$ toward the opposite level. These alternatives exhaust integral abscissas.

It remains to consider $h=m-1$. The reference interval at zero uses the triangle's lower row and all the full upper rows. Their lengths are one. Shear so that the triangle's upper point is directly over its lower left endpoint. Therefore the section at $1/m$ contains
$$
[0,(m-1)/m].
$$
For each full copy $i$, let $a_i'$ be the displacement of its left endpoint on going **down** from the upper to the lower row, and let $\ell_i$ be the lower row length. Moving this copy down and the triangle up keeps level zero. The resulting interval must be contained in $[0,1]$. Hence
$$
0\le a_i',\qquad a_i'+\ell_i\le2.
$$
The lower rows relative to the upper left endpoints are therefore $[0,1]$, $[0,2]$ or $[1,2]$. If necessary use $(x,y)\mapsto(1-x-y,y)$ to ensure that some lower row starts at zero. This exchanges $[0,1]$ and $[1,2]$ in this list and retains the normalization of the triangle.

A center above zero has abscissa in $[0,1]$. Indeed by moving the chosen full copy down, $M$ contains the interval $[0,1]$ at $-1/m$. If its abscissa is zero, the boundary test applies at $(0,0)$ using the left endpoints of this move. If it is one, the same test applies at $(1,0)$ using the right endpoints when the lower length is one. If that length is two, the lower interval extends past one and mixing with the center extends the section at zero. So no center is above zero.

Let a center be $(x,-k)$ with $k\ge1$. Mixing with the interval at $1/m$ forces $0\le x\le k+1$. Equality on the left or right violates the boundary test at $(0,0)$ or $(1,0)$ respectively, using the move from the corresponding endpoint of the triangle's lower edge to its upper point. Thus
$$
1\le x\le k .
$$
If $k\ge2$, take the bottom row of $M$ at $-(m-1)/m$. Its interval is
$$
[l/m,(m+r)/m],\qquad l=\sum_i a_i'\le m-2,\qquad
r=\sum_i(a_i'+\ell_i-1)\ge0,
$$
where the sums are over full copies. Mixing this interval with the center gives at level $-1$ the interval
$$
\left[\frac{(k-1)l+x}{m(k-1)+1},
\frac{(k-1)(m+r)+x}{m(k-1)+1}\right].
$$
Its left endpoint is strictly below one and its right endpoint is at least one. Strict inequality on the right puts $(1,-1)$ in the interior of $Q$. Equality requires $x=1$ and $r=0$, so every lower row is $[0,1]$ relative to its upper row. The vertical segment in $M$ obtained by moving one full right endpoint downward from level zero then gives the boundary test at $(1,-1)$. This excludes $k\ge2$. Both centers would have to equal $(1,-1)$, a contradiction.

### Case 2. The extreme levels of $M$ are consecutive integers

Normalize them to zero and one. First exclude a center strictly below zero. If it exists, the section at zero is a unit interval with integer endpoints because all the lower rows have length at least one. Normalize it to $[0,1]$. All lower rows have length one. Raise one full copy, whose upper row has left displacement $a$ and length $\ell\ge1$ relative to its lower left endpoint. At $1/m$ we obtain
$$
[a/m,(a+m-1+\ell)/m].
$$
Mixing this interval with a center $(x,-k)$, $k\ge1$, forces
$$
0\le x+ka,\qquad x+k(a+\ell-1)\le0.
$$
Hence $\ell=1$ and $x+ka=0$. The boundary test applies at $(0,0)$ using the move between the left endpoints.

Now suppose a center is above one. Replace $y$ by $1-y$. The thin side of the triangle, consisting of a single point, is now on the lower row, and the center is $(x,-k)$ with $k\ge1$. The lower section of $M$ has length at least $(m-1)/m$. Its endpoints are multiples of $1/m$ and it has no interior integer. Its length is therefore one or $(m-1)/m$.

If its length is one, normalize the section to $[0,1]$. Moving the triangle alone to its upper row gives an interval $[a/m,(a+m+d')/m]$ at height $1/m$, where $a$ is the displacement to its upper left endpoint and $d'\ge1$ its upper length. Mixing with the center forces $0\le x+ka$ and $x+k(a+d')\le1$. Thus $x+ka=0$, and the move to the upper left endpoint gives the boundary test at $(0,0)$. This argument also covers $m=2$.

In the remaining case all full lower rows have length one. After reflection and translation in $x$, the lower interval of $M$ is $[0,(m-1)/m]$. This normalization is possible because such an interval with endpoints in $\frac1m\mathbb Z$ and no interior integer has an integer endpoint. Shear so the triangle's upper left endpoint is directly over its lower point. Let its upper length be $d'\ge1$. Raising the triangle gives at $1/m$ the interval $[0,(m-1+d')/m]$. Mixing with the center forces
$$
x\ge0,\qquad x+k(d'-1)\le1.
$$
Here we use that the section of $Q$ at zero contains $[0,(m-1)/m]$, so it cannot extend below zero or above one. Equality $x=0$ violates the boundary test at $(0,0)$. Hence $x=1$ and $d'=1$.

For any full copy let $a$ be its upper left displacement and $\ell\ge1$ its upper length. Raising it alone gives $1+ka\ge0$ by the left endpoint test, with equality forbidden by the boundary test at $(0,0)$. Thus $a\ge0$. Raising it together with the triangle gives right endpoint $(m-1+a+\ell)/m$ at level $2/m$. Since the center has abscissa one, this endpoint cannot exceed one, so $a+\ell\le1$. Every full upper row is consequently $[0,1]$ relative to its lower row. Keeping the triangle raised and moving one full right endpoint upward gives a vertical segment at $x=1$ between levels $1/m$ and $2/m$. The boundary test at $(1,0)$ now excludes this center too.

Both centers therefore lie on the two integer levels of $M$. Subtract the affine function on the projected simplex whose values at the corners are their lower levels. The new reading at every corner is binary. At $q$ the subtracted value is the lower level of $M$, so the centers are binary too. Each full corner splits $2+2$ between these levels and the triangle splits $2+1$. On each level containing a center label the remaining height is one-dimensional. By [the one-coordinate inequality (1)](replacement.md#an-elementary-restriction-with-one-free-coordinate), the total center population is at most the total weight of singleton corner rows, which is one. This contradicts the double center.

The two cases exhaust width one. Every primitive direction gives $M$ width in $\frac1m\mathbb Z$ and at least one, proving the theorem. $\square$

This restriction leaves the case where the weighted mean has width greater than one in every primitive direction. It does not assume that a minimum-width direction for each corner separately is the same across the support.

## Three common edge directions

The following class can have width greater than one in every integral direction, so it requires a different argument.

**Proposition.** Suppose in a basis $e,f$ of the signed lattice $L$ the triple is a translate of $\{0,e,f\}$, and every full corner is a translate of the four vertices of a parallelogram generated by two of $e,f,e-f$. The exceptional pattern is impossible. The pair of generators can differ at every corner.

**Proof.** Embed the height plane in three-coordinate notation, identifying $e,f$ with $e_1-e_3,e_2-e_3$ respectively, where $e_1,e_2,e_3$ are the standard vectors. Up to integral translations the triangle is the standard simplex $\Delta=\operatorname{conv}\{e_1,e_2,e_3\}$. Each full polygon is the sum of two segments of the form $[e_j,e_k]$. Count copies with corner multiplicities. Write $n_i$ for the number of segments omitting $i$. Then
$$
\sum_i n_i=2m-2,\qquad n_i\le m-1.
$$
After scaling by $m$ and translating, the polygon $M$ becomes
$$
P=\left\{x\in\mathbb R^3:\ \sum_i x_i=D,\quad 0\le x_i\le W_i\right\},
\qquad D=2m-1,\quad W_i=D-n_i .
$$
Indeed the coordinate extrema are as displayed. Every edge of the sum is parallel to an edge of a summand, so its supporting line fixes one of the three coordinates. This proves equality with the displayed intersection. The image of the original lattice is an integral translate of
$$
m\left\{z\in\mathbb Z^3:\sum_i z_i=0\right\}
$$
in the plane $\sum_i x_i=D$. In particular the lattice points are specified by three fixed residue classes modulo $m$ and this one sum constraint.

The coordinate widths of $M$ in the original lattice are $W_i/m$. By the width theorem we can assume $n_i\le m-2$ for every $i$, so $W_i\ge m+1$ and $n_i\ge2$ by the sum formula.

We use a consequence of the boundary test. Whenever a lattice point lies in the relative interior of a side of $P$, **both transformed center heights must lie strictly on the inner side of its line**. A center strictly outside would put that lattice point in the interior of the larger convex hull, which is impossible. A center on the line either belongs to $P$ or can be mixed with a point farther along the side to hit the lattice point. The latter point can be taken in the relative interior of the side. This gives the required primitive difference in the original height lattice. In fact a nondegenerate face is the sum of the corresponding faces of the summands and at least one summand supplies a full unit edge. Every relative interior point can use all the endpoints on these faces, by the positive-mixture argument used for $Q$ above. The boundary test therefore excludes this center as well.

Take representatives $r_i\in\{1,\ldots,m\}$ of the lattice residue classes. Their sum can only be $m-1,2m-1$ or $3m-1$. If the sum is $2m-1$, these representatives already give an interior lattice point of $P$.

If the sum is $m-1$, adding $m$ to any one representative gives the required total. Avoiding the interior of $P$ requires $r_i\ge W_i-m$ for every $i$. The two sides sum to $m-1$, so equality holds throughout. Each of the three additions now gives a lattice point interior to the corresponding upper side $x_i=W_i$. Thus both center heights satisfy $x_i<W_i$ for each $i$. The residue restriction forces $x_i\le r_i$ throughout, inconsistent with the total $2m-1$.

Finally suppose the sum is $3m-1$. The representatives are $(m,m,m-1)$ up to permutation. The points $(0,m,m-1)$ and $(m,0,m-1)$ are lattice points interior to the first two lower sides. Thus a center must be of the form
$$
c=(am,bm,(2-a-b)m-1),\qquad a,b\in\mathbb Z,\qquad a,b\ge1 .
$$
Put $w=(m,m,-1)$. If $a+b>2$, the point $w+s(w-c)$ belongs to the interior of $P$ for $s$ just above $1/((a+b-2)m)$. Indeed at that value its last coordinate is zero and its first two coordinates are between $m-1$ and $m$, strictly inside their respective bounds. Thus $w$ is an interior lattice point of the convex hull of $P$ and $c$. It follows that the only possible center height is $w$, which cannot accommodate two distinct labels. $\square$

This proof handles three distinct parallelogram shapes with no shared pair of directions. Arbitrary integral changes of the individual corner shapes are still outside the proposition.

## Excluding a maximal lattice-free triangle of type 3

**Theorem.** The convex hull $Q$ above cannot be contained in a lattice-free triangle $B$ having exactly three lattice points on its boundary, one in the relative interior of each side. This is the type 3 case in the [classification of planar maximal lattice-free sets](https://www.ams.jhu.edu/~abasu9/papers/polyhedrality_of_triangles.pdf#page=3).

### A norm adapted to the containing triangle

The three contact points form a unimodular triangle by Pick's formula, since the open segments between them and the interior are inside $B$. Use them as barycentric coordinate points $e_1,e_2,e_3$, so lattice points have integer coordinates summing to one. Map $B$ to the standard simplex by its own barycentric functions $r_i$, with $r_i(e_i)=0$. In the contact coordinates the matrix of this affine map is
$$
A=\begin{pmatrix}0&a&1-b\\1-c&0&b\\c&1-a&0\end{pmatrix},
\qquad 0<a,b,c<1.
$$
After relabeling we may assume
$$
a=\max(a,b,c),\qquad a+b,\ b+c,\ c+a<1 .
$$
Indeed the three permutations of $(-1,1,1)$ cannot belong to $B$. Their images require respectively
$$
b+c<1\ \text{or}\ a+c>1,\quad
a+b>1\ \text{or}\ a+c<1,\quad
a+b<1\ \text{or}\ b+c>1.
$$
These imply that all three pair sums are strictly on the same side of one. Reversing the order complements the three parameters up to permutation, and cyclic relabeling then puts the largest first.

For a polygon $K$ in the contact plane put
$$
C(K)=1-\sum_i\min_K r_i,\qquad
w(v)=\max_i |(Av)_i| \quad (\textstyle\sum v_i=0).
$$
The cost $C$ is translation invariant, monotone and additive under Minkowski sums after identifying the plane with its translation space. Indeed it is the sum of support functions at the negatives of the three linear parts, whose sum is zero. The cost of a segment of displacement $v$ equals $w(v)$, since the three entries of $Av$ sum to zero. Thus $C(K)$ dominates $w(v)$ for every difference of two points in $K$. As $M\subset B$,
$$
C(T)+\sum_{\text{full copies }i} C(K_i)=m C(M)\le m, \tag{1}
$$
where $T$ is the triangle and $K_i$ are the full polygons with repetitions.

Write $h=(0,1,-1)$, $u_j=(1,j,-1-j)$ and
$$
\sigma=1-a,\qquad \tau=1-\max(b,c).
$$
Thus $0<\sigma\le\tau$ and $\sigma+\tau>1$. The following estimates hold.
$$
w(h)=\sigma,\qquad w(u_j)\ge\tau,\qquad
w(u_j)+w(u_k)\ge1+\sigma\quad (|j-k|\ge2).
\tag{2}
$$
Also every lattice vector $v$ with $|v_1|\ge2$ has $w(v)\ge1$. For this last assertion assume $v_1\ge2$. If $v_2\ge0$ the first entry of $Av$ is at most $-2(1-b)$. If $v_3\ge0$ the second entry is at least $2(1-c)$. Otherwise the first entry is at most $-a-(1-b)\le-1$.

To verify (2), the first and third entries of $Au_j$ for $j\ge0$ give lower bounds $1-b+(1-a-b)j$ and $c+\sigma j$. For $j=-l\le-1$ the second and third give $1-c+b(l-1)$ and $\sigma l-c$. For two nonnegative indices separated by at least two the sum is at least $1-b+2\sigma+c\ge1+\sigma$. For two negative ones it is at least $1-c+3\sigma-c\ge1+\sigma$. With opposite ranges the two minimal pairs to check are $(-1,1)$ and $(-2,0)$, giving $1-c+\sigma+c$ and $1-c+b+1-b$ respectively.

### The cost forces three directions

Each full lattice polygon is a trapezoid, possibly a parallelogram, by [the diagonal argument](replacement.md#which-shapes-need-this-test). It contains an integral parallelogram of positive area. More precisely, with primitive base vector $g$, shorter length $l\ge1$ and longer length $l+t$, it is the sum up to translation of $[0,lg]$ and the triangle with vertices $0,v,v+tg$, where $v$ and $v+tg$ are the two transverse edges. When $t=0$ this triangle is a segment. Thus one can bound the cost below by the sum of $l w(g)$ and the cost of this triangle. In particular either transverse edge can be used together with the shorter base.

Every full polygon costs at least $\sigma+\tau>1$ by independence, and $T$ costs at least $\tau$. Thus any collection of copies including $T$ costs at most its cardinality, by (1) applied with the lower bound on the remaining full polygons. No edge of $T$ has first coordinate of absolute value at least two, since that would cost at least one while the $m-1$ full copies each cost strictly more than one. No shorter base or transverse edge of a full polygon can have such a coordinate either, since it would cost at least $1+\sigma$ together with an independent segment, exceeding the budget when $T$ is included. A longer base of first-coordinate width two can still occur. However its excess $tg$ cannot have first coordinate of absolute value at least two, by the same argument applied to the triangle summand.

There is a full copy in which both independent segments can be chosen nonhorizontal, meaning that their first coordinates are nonzero. Otherwise every full copy has first-coordinate width one. In detail, a horizontal base gives width one by the transverse-edge bound. A nonhorizontal base and two horizontal transverse edges give a parallelogram of width one. In the other cases the required choice is possible. Since $T$ also has width one this would contradict the width theorem. Call such a choice a pair of nonhorizontal segments. Its cost bound is $2\tau$.

No edge of $T$ can have horizontal length at least two in lattice units, as $2\sigma+2\tau>2$ using the preceding pair elsewhere. Likewise no shorter base or transverse edge of a full polygon can have horizontal length at least two, since the cost together with $T$ would be at least $2\sigma+2\tau>2$. If a full polygon has horizontal base with $t\ge2$, its cost is at least $3\sigma$ by the segment and triangle decomposition. Adding $T$ and the nonhorizontal pair in another copy gives at least $3\sigma+3\tau>3$. Hence $l=1$ and $t\le1$ for every full copy.

Orient all nonhorizontal transverse edges, shorter bases and edges of $T$ as $u_j$. Their indices differ by at most one. To verify this, suppose two such indices differ by at least two. Here are all the possible locations.

* In $T$ this would give a horizontal edge of length at least two. In the same full copy, the two transverse edges cannot have indices that far apart since their difference before orientation is $tg$ with $t\le1$ and $|g_1|\le1$. A base and a transverse edge of this kind cost at least $1+\sigma$, already impossible with $T$.
* In $T$ and a full copy, the two selected vectors cost together at least $1+\sigma$. The other independent segment of the full copy costs at least $\sigma$. If it can be chosen nonhorizontal, its cost is at least $\tau$ instead and the total exceeds two. Otherwise a different copy supplies the nonhorizontal pair, giving total at least $1+2\sigma+2\tau>3$.
* In two different full copies, include their two other independent segments and $T$. If one of those other segments can be chosen nonhorizontal the cost is at least $1+\sigma+\sigma+\tau+\tau>3$. Otherwise include the separate nonhorizontal pair, giving at least $1+3\sigma+3\tau>4$.

In these counts, a selected nonhorizontal segment in a full copy admitting a nonhorizontal pair always extends to such a pair. Indeed if the selected segment is a base, use a nonhorizontal transverse edge, and if it is transverse the base must be nonhorizontal.

We have proved that every edge is parallel to one of $h,u_j,u_{j+1}$ for some fixed $j$. These are three unimodular directions since $u_{j+1}=u_j+h$. The triangle $T$ and every nondegenerate triangle summand of a full copy are consequently translates of a common unit triangle or its negative. Opposite orientations cannot occur. Indeed the sum of the cost of a triangle and its negative is the sum of the three edge costs, because its difference body is the sum, up to translation, of the three edge segments. An opposite triangle in a full copy would therefore give, with the additional base segment and $T$, cost at least $2\sigma+2\tau>2$.

### Returning to residues

Use the coordinates of the preceding three-direction proposition, taking $T$ as $\Delta$. Each full copy now contributes either two distinct edge segments or one edge segment and a translate of $\Delta$. If there are $s$ copies of the second kind, the same description of $P$ holds with
$$
D=2m-1,\qquad W_i=D-n_i,\qquad \sum_i n_i=2m-2-s .
$$
The width theorem still gives $W_i\ge m+1$. For representatives with sum $m-1$ one now needs $r_i\ge W_i-m$ with the right sides summing to $m-1+s$. This is impossible if $s>0$ and the earlier proof applies if $s=0$. Sum $2m-1$ still gives an interior point. For sum $3m-1$ the earlier argument uses only the two lower faces. Each supplies a primitive edge from the original triangle $T$ itself, so the boundary test remains valid. This finishes the proof. $\square$

### A boundary condition for the other two triangle types

If a maximal lattice-free triangle of type 1 or 2 contains $Q$, then **$M$ must meet every side**. Indeed one may use the same argument with all pair sums at most one, provided the budget inequality (1) is strict. With $\sigma+\tau\ge1$ the contradictions from the cost bounds still hold, as each shows total cost at least $m$. All other estimates remain unchanged. A side missed by $M$ makes (1) strict.

Here is why the contacts can be chosen with the indicated weak inequalities. In type 1 the vertices are integral and the unique interior lattice point of each edge is its midpoint. Hence $a=b=c=1/2$.

In type 2 choose a side with at least two interior lattice points and call it the third side. Use lattice coordinates where it is horizontal at height zero. Pick the contacts on the other two sides. The triangle of these contacts with any interior lattice point of the third side is unimodular as before. In particular the first two contacts lie at height one and are one horizontal unit apart. For a direct verification, the signed doubled area of the contact triangle is always one and its sign is fixed by the cyclic order. Taking the difference of these determinants for two choices on the third side shows the first two heights agree. The common height and the integral horizontal separation then multiply to one.

Let the base have length $l>1$ and choose the third contact nearest its right endpoint. Its distance $\delta$ from that endpoint is at most one and strictly less than $l-1$, since there is at least one other interior lattice point. Order the first two contacts from left to right. In the matrix above $c=1-a=(l-1)/l$ by similar triangles at height one, and $b=\delta/l$. Thus $a+c=1$ and the other two pair sums are at most one. A cyclic relabeling completes the normalization.

In fact the budget argument needs only $M\subset B$. Once the directions have been restricted, the residues and boundary tests use the original hull $Q$, irrespective of whether the particular containing triangle also contains the center heights. In particular a triangle containing $M$ with one strict side inequality is impossible even when the two center heights are outside that triangle. This yields a further condition for a type 2 triangle containing $Q$. **Both centers lie on the long side, and $M$ contains the full segment between the two other contacts.**

Indeed consider one of the two sides incident to the fractional apex. If its unique interior lattice contact lies outside $M$, then the compact segment or point where $M$ touches that side lies entirely to one side of the contact. Pivot the line slightly about the contact so that this intersection moves strictly inside, keeping the other two defining lines fixed. All vertices of $M$ now lie strictly on the inner side of the rotated line by finiteness. The new triangle is still lattice-free. For small rotations it lies in a fixed bounded region, and every lattice point in that region formerly outside stays outside. The three contacts stay on their respective lines. Any further boundary lattice points are on the fixed base line, including any integral base vertices, since the apex is fractional. Each edge retains a contact in its relative interior, so this is still a type 2 triangle. This contradicts the strict budget test. Both nonbase contacts thus belong to $M$. Neither can be a center, and every other boundary lattice point lies on the base.

## Excluding type 1 by the three midpoints

**Theorem.** The convex hull $Q$ cannot lie in a type 1 maximal lattice-free triangle.

**Proof.** Such a triangle has integral vertices and a unique lattice point in the relative interior of each edge. These points are the midpoints. By Pick's formula the area in lattice coordinates is two. Taking one vertex as origin, halving the two outgoing edge vectors thus gives a lattice basis. Use the resulting coordinates to write the containing triangle as
$$
2\Delta=\{x_i\ge0,\ x_1+x_2+x_3=2\}
$$
with lattice points having integral coordinates in this plane.

All three midpoints belong to $M$. Indeed, if one were absent, pivot the line of that side about its midpoint to leave the whole of $M$ strictly inside that half-plane, as in the preceding argument. The other sides remain fixed. All three original vertices remain on fixed lines, so none can become an interior lattice point. For a sufficiently small nonzero rotation the triangle is still lattice-free and all three original midpoints are in the relative interiors of their respective sides. At one end of the rotated line a fixed side has extended past its old vertex, which is now a second contact on that side. The other two sides have a single contact each and meet at a fractional vertex. This is a type 2 triangle, impossible by the strict budget test for $M$.

The center heights are therefore two vertices, say $2e_1,2e_2$. In particular along $x_3=0$ the face of $M$ cannot have a primitive difference contributed by any one summand. If it did, this face would be a segment containing the midpoint $e_1+e_2$. A relative interior point of the face distinct from the midpoint could be mixed with the center on the other side to reach the midpoint. Using all available face labels gives the boundary test, a contradiction.

For each corner polygon $K$, use integral coordinates in the plane of coordinate sum two, and subtract its three coordinate minima. The resulting lattice polygon $K'$ lies in $d_K\Delta$, where $d_K=2-\sum_i\min_K x_i$. As $M$ meets every side of $2\Delta$, the shifts sum to zero over the $m$ copies. Thus
$$
mM=\sum_K K',\qquad \sum_K d_K=2m .
$$
A full polygon has $d_K\ge2$ because $\Delta$ has only three lattice points. The triangle has $d_T\ge1$, and equality would make it $\Delta$ after shifting, providing a primitive edge on $x_3=0$. Hence every summand has degree two.

A full summand has four vertices among the six lattice points of $2\Delta$, with no three collinear. If it uses one vertex of $2\Delta$, it uses all three midpoints. If it uses two vertices, the other two points are the midpoints of the edges incident to the third vertex. It cannot use three vertices. Since a primitive edge on $x_3=0$ is forbidden, only the following two shapes remain.
$$
P=[e_1,e_3]+[e_2,e_3],\qquad
R=[e_1,e_2]+\Delta .
$$
On each of $x_1=0$ and $x_2=0$ both shapes have a primitive edge. Therefore on each of these two faces of $M$ we must have $x_3\le1$. Otherwise a point in the relative interior with $x_3>1$ could be mixed with the center on that side to reach its midpoint, again violating the boundary test.

Let $n$ be the number of copies of $P$. For $i=1,2$, put $t_i=\max\{x_3:x\in T',\ x_i=0\}$. On that face $P$ contributes maximum two and $R$ contributes maximum one. Hence
$$
(m-1)+n+t_i\le m,\qquad i=1,2.
$$
In particular $T'$ omits $2e_3$, so its third-coordinate width is at most one. Since $P$ and $R$ have third-coordinate widths two and one respectively, the width theorem forces $n\ge1$. Thus $n=1$ and $t_1=t_2=0$. But the triangle needs some lattice vertex with $x_3>0$. Such a point of $2\Delta$ has $x_1=0$ or $x_2=0$, violating one of these two equalities. $\square$

## Excluding type 2 by rounding the two sides

**Theorem.** The convex hull $Q$ cannot lie in a type 2 maximal lattice-free triangle.

**Proof.** Normalize the long side to $y=0$, with the other two contacts $(0,1),(1,1)$ as above. Both centers are on $y=0$, and $M$ meets that line and contains both contacts. Write the other two inequalities as
$$
x\ge p(y-1),\qquad x\le 1-q(y-1).
$$
By replacing $x$ by $x-n(y-1)$ for an integer $n$, arrange $0\le p<1$. The base interval $[-p,1+q]$ contains two distinct integer center abscissas, so $q\ge0$. Translate each corner polygon vertically to have minimum zero. The translations are integral and sum to zero across copies since $\min_M y=0$. They thus preserve $M$ and the centers and extend to an affine function of the projection.

For each of the $m$ summands $K$, including the triangle $T$, form the interval
$$
[L_K,R_K]=
\left[\min_K\{x-p(y-1)\},\ \max_K\{x+q(y-1)\}\right].
$$
These are the two intercepts at level one of the corresponding parallel supporting lines. By the two contacts of $M$,
$$
\sum_K L_K=0,\qquad \sum_K R_K=m. \tag{3}
$$

**Rounding.** Each interval contains the integral abscissa of every vertex at height at least one. Thus it contains at least one integer. For a full polygon it contains at least two distinct integers. Indeed at least two vertices are above level zero. If all such vertices have the same abscissa $k$, there are exactly two of them, one at height at least two. The two lower abscissas are either both less than $k$ or both greater. Equality would give three collinear labels. Straddling $k$ would put the lower of the two elevated vertices in the convex hull of the other three vertices. In the first case
$$
L_K\le\min(k-2+p,k-p)\le k-1,
$$
and in the second
$$
R_K\ge\max(k+2-q,k+q)\ge k+1 .
$$
This proves the assertion.

The sum of the rounded lengths $\lfloor R_K\rfloor-\lceil L_K\rceil$ is therefore at least $m-1$. By (3) the two rounding losses
$$
\sum_K(\lceil L_K\rceil-L_K),\qquad
\sum_K(R_K-\lfloor R_K\rfloor)
$$
are nonnegative integers whose sum is at most one. Thus either every left intercept is integral or every right intercept is integral. Reflect $x$ to $1-x$ if needed to take the first alternative. This exchanges the parameters and sends $[L_K,R_K]$ to $[1-R_K,1-L_K]$. Apply an integral shear again to restore $0\le p<1$. Under $x'=x-n(y-1)$ the new parameters are $p-n,q+n$, leaving both intercepts unchanged. Again $q\ge0$ since there are two base centers.

Subtract $L_K$ from the horizontal coordinate in each summand. These integral translations sum to zero. For repeated copies of a corner the same translation is used. We continue to denote the resulting right intercepts by $R_K$, so $\sum R_K=m$. Now every vertex has $x\ge p(y-1)>-1$, hence $x\ge0$. Both centers also have $x\ge0$ by the base interval. We have obtained the containment
$$
Q\subseteq\{x\ge0,\ y\ge0,\ x+q y\le1+q\}.
$$
In fact $q>1$. For $q=0$ the horizontal width is at most one, and $q=1$ gives the excluded type 1 triangle. For $0<q<1$ the new triangle is of type 2 with its long side on $x=0$. The latter contains $(0,1)$ and $(0,2)$ in its relative interior. The other two sides have the single interior lattice contacts $(1,0)$ and $(1,1)$, and meet at the fractional vertex $(1+q,0)$. There is no interior lattice point since $x,y\ge1$ would give $x+qy\ge1+q$. Both centers would have to be on $x=0$ as well as $y=0$, which is impossible.

**Counting the lower labels.** The rounding observation now gives
$$
R_K\ge1 \quad(K\ne T),\qquad R_T\ge0,\qquad
\sum_{K\ne T}(R_K-1)+R_T=1. \tag{4}
$$
A vertex of height at least two contributes at least $q>1$ to the maximum defining $R_K$. In particular $T$ has height one. Some full copy has height at least two, since otherwise $M$ would have width one in $y$. That copy uses a positive part of the excess in (4), so $R_T<1$. The two abscissas at an upper pair would be distinct nonnegative integers. Hence the triangle has only one upper label and two lower labels.

Restrict now to the lower labels of each corner and the two center labels, all at $y=0$. The [one-coordinate inequality (1)](replacement.md#an-elementary-restriction-with-one-free-coordinate) gives at least two copies of corners with a single lower label. These copies are full because the triangle has a lower pair. Each such full copy has height at least two and so uses at least $q-1>0$ of the excess in (4).

Choose two of these copies. Each has $R_K<2$ because the other uses positive excess. Consequently there is no vertex at height three or more. At height two the only possible vertex is $(0,2)$, and at height one the abscissas are zero or one. The unique lower vertex therefore has three companions
$$
(0,1),\quad(1,1),\quad(0,2).
$$
The lower vertex has to be $(1,0)$. Indeed its segment to $(0,2)$ must cross the middle row strictly between the other two vertices, by convexity and the absence of three collinear points. The right support $x+q(y-1)$ on each of these two copies is thus maximized only at height two.

No other copy can attain its right support at height zero. On a full copy this would require a lower vertex of abscissa at least three, since $x-q=R_K\ge1$ and $q>1$. It would use at least $2-q$ of the excess. On the triangle an abscissa at least two is required, again using at least $2-q$. Together with the two selected copies the required excess would be at least
$$
2(q-1)+(2-q)=q>1 ,
$$
contrary to (4).

Every right-support maximizer of the mean $M$ must average maximizers of all the summands, since their support values add. Two of them have height two and all the others have height at least one. Such an average cannot give the contact $(1,1)$. This last contradiction proves the theorem. $\square$

Together, the width and triangle exclusions leave only maximal lattice-free quadrilaterals as possible containers of $Q$. See the [quadrilateral calculation](quadrilateral.md) for a special case and [the localized theorem](balance.md) for the general reduction and conclusion.
