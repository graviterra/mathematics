# Three ternary readings in dimension four

**Theorem.** A rational unit configuration in dimension four admitting three independent ternary readings has at most 21 labels. This permits arbitrary rational heights in the fourth coordinate. Twenty are attained by the [six-pair construction](../plane/TWENTY.md). The [sharpened proof](TWENTY.md) builds on this reduction and excludes 21 as well.

Use the three readings as a projection onto $T=\{-1,0,1\}^3$. A point, line or plane in projection holds at most $2,4,9$ labels since its inverse image has dimension one larger. We use these small-rank capacities throughout. For an arbitrary hollow three-dimensional projection [Peng and Wu, Theorem 1.4](https://doi.org/10.5281/zenodo.25066650) give 20. The case of interest here allows interior lattice points in the projection.

Suppose 22 labels are retained. The projection spans three-space by the plane capacity.

## 1. The projection surrounds zero and generates the grid

If the projection lies in a closed halfspace through zero, we may choose a supporting normal perpendicular to two independent ternary vectors. Indeed, extend a feasible nonzero form to a weak choice of signs on the whole cube. The resulting cone of forms is pointed since the cube spans. On an extreme ray the tight rows have rank at least two, as otherwise a perturbation off the ray in both directions would be possible. Up to signs, permutations and scale, cross products give only $001,011,111,112$.

For $001$ use two planes. For $112$ the layer at last coordinate $-1$ holds at most two labels since both other coordinates are then fixed. The two other layers give at most eighteen. For $011$ and $111$, let $k$ be the number of active coordinates and $s$ their sum, which is nonnegative. Count each active coordinate's zero layer once and its positive layer twice. Add twice the plane $s=0$ and once $s=1$. Every site receives at least $k+2$ incidences. The cost $9(3k+3)$ is less than $22(k+2)$ for both $k=2,3$. Thus zero is interior to the projection.

If the projected lattice is proper, the points obey a nontrivial congruence modulo a prime, by the determinant argument in the [main note](README.md). For odd primes there are at most nine sites by fixing two coordinates. At two, a single active coordinate uses at most two planes. A pair with odd sum allows four projected lines. With even sum, the levels of half that sum give a central plane and two lines, of total capacity 17.

With three coordinates and odd sum the projection consists of corners and signed axes. Counting the twelve face diagonals gives $3C+2A\le48$ where $C,A$ count labels on corners and axes. Since $A\le12$, the total is at most 20. With even sum there are only the origin and the twelve signed permutations of $(1,1,0)$. On the four planes through zero with normals $(1,\pm1,\pm1)$ each of these sites occurs at least twice. Thus there are at most $4\cdot9/2=18$ labels. Hence the projected lattice is all of $\mathbb Z^3$.

## 2. Bounding both sides of the central fiber

Keep the three projected coordinates $v$ and choose a rational affine height $h$ so the signed affine lattice is $\mathbb Z^4$. Indeed choose a lattice lift of zero, a lift of each coordinate step in the difference lattice, and a primitive generator of its rank-one vertical kernel. They give the required affine coordinates. The hull of the configuration is full dimensional by the three-space cap.

The vertical fiber over zero is a nondegenerate interval with no integer strictly inside. An interior point of this interval is interior to the hull, since any supporting form there would descend to the projection, where zero is interior. And an interior lattice point of the hull is forbidden. It would admit a strictly positive rational average on all labels by first reserving small equal weights at each one. Translate heights by an integer to place the interval in $[0,1]$.

There are linear forms $a,b$ on three-space such that for every label
$$
 a\cdot v\le h\le1+b\cdot v.
$$
Use supporting hyperplanes at the ends of the interval. They have nonzero vertical coefficient, and the two intercepts may be moved outward to zero and one. The two polyhedra of feasible slopes are bounded since zero is interior to the projected hull. Pick a vertex of each separately. Each is determined by three independent tight projected rows. The absolute value of a ternary three-row determinant is at most four. Thus every slope component lies in $\tfrac1{12}\mathbb Z$. The fractional parts of a feasible vertex must permit three independent ternary vectors on which the form is integral. The [checker](check_width.py) finds 25 possibilities.

Subtract a common integral linear form from the heights and both slopes to put $a$ in $[0,1)^3$. Reflect and permute the projected coordinates, renormalizing $a$ as needed, so that
$$
 w=b-a=(x,y,z),\qquad x\ge y\ge z\ge0.
$$
Every projected point satisfies $w\cdot v\ge-1$.

## 3. The slope difference cannot escape

Because the projection meets the strictly negative side of every nonzero form, the forms $100,110,111$ imply
$$
 x\le1+y+z,\qquad y-z\le1,\qquad \min(z,y+z-x)\le1.
$$
On the negative side of $110$ one has $w\cdot v\le -y+z$. Among sites with negative sum, $w\cdot v$ is at most $\max(-z,x-y-z)$. The form $211$ similarly gives $\min(z,x-y)\le1$. In fact, on its strictly negative side either the first coordinate is zero and the last two have negative sum, or the first is negative and the last two have sum at most one.

If $x-z>2$, then $x-y>1$. A site with first coordinate $-1$ must have second and third coordinates both $+1$ in order to satisfy $w\cdot v\ge-1$. Hence this layer together with the other two holds at most $2+9+9$. Thus $x-z\le2$. If $z>1$, the $211$ estimate gives $x-y\le1$, and the $111$ estimate gives $y+z-x\le1$, so $z\le2$. This proves $x\le4$ in every case.

## 4. Exact finite certificates

Enumerate $a$ and the fractional part of $b$ among the 25 possibilities each. Enumerate the nonnegative ordered components of $w$ in twelfths up to four, imposing the three displayed inequalities of Section 3 and $x-z\le2$. This allows some extra cases because the $211$ inequality was used to derive the bound on $x$ and is not imposed separately. There are 2,473 pairs before a final symmetry reduction.

Permute coordinates tied in $w$ and reverse coordinates on which $w$ vanishes. Under the substitution $(v,h)\mapsto(v,1-h)$ the height bounds become
$$
 -b\cdot v\le 1-h\le 1-a\cdot v.
$$
The new slopes are therefore $-b,-a$, with the same difference $w$. An integral shear subtracts the componentwise floor of the new first slope from both slopes. Use these symmetries to keep the lexicographically first $a$ in each orbit, giving 1,213 representatives. For each discarded chart the checker also maps every integral point of its template by an explicit affine bijection to verify exact agreement with a retained template.

For each pair retain all integral points between its two planes. In 657 cases the projected sites are in a closed halfspace already excluded. In 320 more, a coordinate-layer count suffices, using each layer's actual affine rank and the bound of two per projected site.

The remaining 236 lists have [integer certificates](width_covers.json). Each mask in a certificate selects points of the list, in lexicographic order starting from bit zero. The [checker](check_width.py) verifies the ranks of 4,634 flat masks with capacities two, four or nine. It also checks 838 forbidden planar quartets, each of capacity three. A collinear triple suffices for exclusion. Otherwise take the integer coefficients $u_i$ of an affine dependence on the four points. For a rational multiplier $t$, the checker finds strictly positive fractional parts of $t u_i$ summing to one. These give the same mean as the signed integer coefficients $-\lfloor t u_i\rfloor$, by the dependence, so the quartet cannot be present.

A split branches on the absence or presence of one point. At a leaf, subtract the already selected points from each mask capacity. A negative residual is impossible. Otherwise multiply by the nonnegative integer weight at that leaf. Each undecided point needs one million units of coverage. Supply any deficiency at unit cost per unit using its own bound of one. The weighted residual cost plus this supplement and a million for each selected point is strictly less than 22 million at every feasible leaf. The 260 binary splits give 496 leaves in all. The checker uses integer and rational arithmetic and no optimizer.

[Replay output](check_width.log) · [Implications for dimension five](README.md)
