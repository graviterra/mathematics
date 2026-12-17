# Planar private saturation at 121 vertices

Assume the localization, interpolation, ordinary exact-pair payments and numerical hypotheses of the 121-vertex reduction in [REDUCTION121](REDUCTION121.md) and [DEPENDENT](DEPENDENT.md). Let $A$ be the possible saturated carrier and let its **entire** private nonvertex family $Q$ span an affine plane $J$ and have at least six sites. Then this case is impossible. The proof works with the older four-flat cap of 32.

We use the notation

$$
 D=105c-30t+5b-5h,\qquad P=15w+9v,\qquad F=D+(2-1/M)P.
$$

Here $c$ counts private binary colors, $t$ the old vertices in those colors, $b$ the pairs among these vertices of a common color, $h$ old pairs centered privately on $A$, and $w,v$ the net contributions of $A$ in the two ternary counts. The number of carriers is $M$. A minimum-area triangle of private sites gives $c\ge3$ by bisection, and the saturated plane lattice gives $c\le4$. Every old vertex in a private color lies in $J$ by taking its midpoint with the corresponding private site. The degree-one vertices counted in excess triangles also lie there by the three midpoint identities. They are disjoint from the first group, so $t+E\le4$ and $I=2c-t+g-E\ge2$. By the global arithmetic in [DEPENDENT](DEPENDENT.md), $M\ge6$ and it suffices to prove $F>52$ at six, $F>47$ at seven, and $F\ge0$ thereafter. In fact all cases below have $F>68$.

## The geometry of six sites

Choose any six private sites. They satisfy a quartic relation with old vertices in $A$ by localization and the five-dimensional allowance. The relation is supported in $J$. Indeed, contracting by any affine equation of $J$ on $A$ gives an old cubic relation. These are zero below carrier dimension four. In dimension four they have dimension at most one and any nonzero one has full support. If one contraction were nonzero, every old coefficient would be nonzero. A nonzero equation in the kernel of the contraction map would then vanish on all old vertices spanning $A$, impossible since the equation space has dimension two. This proves the support assertion.

There are at most four old vertices in $J$. Unless a line contains six of the selected and old points together, there must be exactly ten points on a conic. Indeed any nine or fewer are quartically independent by the four-group separation of [THREEFLAT](THREEFLAT.md). About each target there are at most four other points along a line and eight in the plane. Thus a relation on ten must have full support. The quadratic evaluation space is totally isotropic for its nondegenerate diagonal pairing, hence has dimension at most five. This gives a nonzero quadratic vanishing on the ten. In every use below the selection includes three collinear points. These force their line as a factor. Then the ten points lie on two lines with five points each and no selected or old point common to both lines. Each holds two old vertices and three private sites by the old line cap. A line with two old vertices will be called an old chord, with those vertices as the endpoints of its whole hull section.

Choose a line $L$ containing a maximum number $k$ of private sites. Then $k\ge3$ by binary midpoint closure. Every interior lattice point of its hull section is private, since a supporting equation vanishing there must vanish on the whole section. In particular the private sites are consecutive on the lattice line.

* If $k=3$, take the triple and any three off-line sites. No line can have six selected and old points, so the conic argument gives two old chords. All off-line private sites lie on the second chord. Indeed for any such selection the same four old vertices occur and the two outside $L$ determine the second chord. There are exactly three off-line sites, by $k=3$.
* If $k\ge4$ and at least two sites are off $L$, select four on $L$ and two off. Only $L$ can hold six selected and old points, since any other line contains at most three selected sites. The conic alternative would give just three selected sites on each line and is impossible. Thus $L$ is an old chord.
* If in addition at least three sites are off $L$, select three on $L$ and any three off it. Three noncollinear off-line sites would prevent six on any line, and the conic alternative would force the three off-line sites onto a line. Thus all the off-line sites are on one line $L'$. Select the three on $L$ avoiding its intersection with $L'$, possible since $k\ge4$. No line then contains four selected sites. The conic argument gives two old chords, each with at least three private sites off their possible intersection.

These exhaust the possibilities. In the one-off-line case we need no assertion about the endpoints of $L$.

## Splitting collisions on one or two rows

A private collision is a pair of distinct points of one ternary residue with common pattern exactly $A$. Its two trisections are distinct private sites $r,s$ and the endpoints are $2r-s,2s-r$. Conversely it is enough to budget all such pairs of extensions lying in the hull. The calculations apply separately to both palettes because the cost is bounded even with all endpoints available.

On each line of at least three private sites retain three consecutive sites. At most two further points occur on that line after truncation, and the three retained sites use three different residues. Separating line collisions costs at most two splits, even if the classes have previously been refined. Indeed each of the three residues already has a retained representative and at most two further points need isolation. A two-site row has at most one conflict by reversing trisection.

When the private sites lie on two parallel rows, even very long rows cost at most **three additional splits** for all cross-row conflicts combined. Give the two rows affine heights 0 and 1 in $J$. Cross-row endpoints have heights $-1$ and 2. Each of these two lines has at most three ternary residues. Before any other refinements, split each raw class with a cross conflict by separating all its points on the height $-1$ line from the rest. Each such split costs one and separates every cross conflict of that raw class. All its separated points are on $A$ because $J$ is contained in the affine span of this face, so the number of identifiers represented outside $A$ does not increase. Subsequent line refinements still obey the preceding bounds. All remaining collision estimates use the same endpoint or line bounds as before. The later high-rank payments only need the resulting separation of low-rank collisions.

For nonparallel situations use the following observation. Suppose $r$ is on $L$ and $p$ is off $L$. If $2p-r$ is in the hull, then for each other private $r'$ of the same binary color on $L$ the point

$$
 p+(r'-r)/2
$$

is private by bisection with $r'$. It lies off $L$ at the same transverse height as $p$. In particular when the row through $p$ parallel to $L$ contains no further private site, a conflict requires that $r$ have no other representative of its color on $L$.

## The price

We use the bounds of eleven pairs at a single center, twenty at two fixed centers, and 24 on any one line from the parallel-chord argument. On an old chord we may use **sixteen**. Indeed, a vertex with two partners centered on that chord would place the three vertices in a plane containing the chord. Off the chord this contradicts the plane cap with the two old endpoints, and on the chord there are only those two endpoints. Thus these pairs form a matching on at most 32 vertices. If the chord has odd primitive lattice length, it actually supplies no pair. Each integral point on it is an old convex combination of odd denominator $d$. Were it also an old midpoint $(x+y)/2$, subtracting $(d-1)(x+y)/2$ from $d$ times the former representation would be an integral affine representation on the combined old support, violating the unit condition after combining the two positive representations. In particular a chord with exactly four private sites has primitive length five. The estimates below also work without this last improvement.

**One off-line site.** Here $k\ge5$ and each binary color on $L$ occurs at least twice. The bisection observation excludes cross conflicts. Four retained sites with at most two splits give $w,v\ge2$. With $h\le24+11=35$ and $t\le4$, we have $D\ge20$, hence $F\ge20+48(2-1/M)>68$.

**Two off-line sites at unequal heights.** Here $k\ge4$, and the same observation again excludes cross conflicts. There are five retained sites and at most three splits including the single possible off-line conflict. Hence $w,v\ge2$. The bounds $h\le16+20=36$, $c\ge3$ and $t\le4$ give $D\ge15$ and $F>68$.

**Two off-line sites on a parallel row.** The two colors on $L$ each have at least two representatives. Neither can occur on the other row, since a midpoint across rows would lie strictly between them. The two off-line sites also differ in color, by midpoint closure. Thus $c=4$, while $h\le36$ gives $D\ge120$. With five retained sites the total split cost is at most $2+1+3=6$, so $w,v\ge-1$ and $F>120-48=72$.

**Two old chords with at least three off-intersection sites each.** Each line uses two binary colors off the intersection. This follows from consecutive spacing for disjoint lists and from deleting at most one point from a list of at least four otherwise. These color sets are disjoint since a midpoint of points on opposite lines away from the intersection lies on neither line. Thus $c=4$, and no private site is common to the two lines. We have $h\le32$, so $D\ge140$. The two lines cost at most four splits together. If parallel they cost at most three more by the row separation. Otherwise a cross conflict requires a singleton color on each line by the bisection observation, hence both lines have exactly three sites and only their two middles can conflict. Thus in every case six retained sites cost at most seven splits. This gives $w,v\ge-1$ and $F>140-48=92$.

These bounds exclude the planar private saturation case under the stated assumptions, irrespective of the number of private sites in the plane.
