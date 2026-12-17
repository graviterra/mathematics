# A proposed upper bound of 31 in dimension four

A rational unit configuration forbids a positive rational convex combination of at least two distinct labels equalling a signed integer affine combination of the same labels. Coefficients in the signed combination may vanish. This property passes to subsets. Our claim is that **32 labels are impossible in dimension four**. With the known lower construction this gives $20\le L(4)\le31$.

This is written mathematics with an exact arithmetic check. We use [Peng and Wu, Rank-Four Erdős–Ginzburg–Ziv Stabilization and an Upper Bound of 32, §§2–6](https://doi.org/10.5281/zenodo.25066650), in particular the rank-three cap and structure, cubic independence and localization. We work precisely at the size where their cubic space can have **three** additional dimensions. We do not assume their two-dimensional allowance at 32.

## Faces and shared sites

Suppose there are 32 old labels. They span four dimensions. Use their generated affine lattice. They are vertices and their hull has no interior lattice point. Indeed any rational point in the relative interior of a face is a rational average with positive weights on every vertex there. An integral affine expression for it on those same vertices would violate the unit condition.

A site means a lattice point of this hull. Mark every face with a nonvertex site in its relative interior. Call the maximal marked faces carriers. The pattern of a site is the set of its carriers. Every nonvertex has a nonempty pattern. The pattern of any positive average is the intersection of the patterns of its terms. Every carrier has a private site, a nonvertex with that carrier alone. Call a site exact AB if it is a nonvertex on exactly the two indicated carriers.

Colors are residues modulo two. The midpoint of two different sites of one color is integral, hence they share a carrier. A private color, one used by a private site, occurs only on its own carrier. Every matching old vertex x lies on the line of two private sites q and (x+q)/2. A family of private sites of dimension r uses at least r+1 colors. Indeed take a simplex of minimum positive r-volume in that family and bisect an edge of equal colors. It uses at most $2^r$ colors by the saturated lattice of its flat.

There are at least three carriers. With M carriers at most $9M$ labels lie on them, and at most $16-M$ can lie off them by the midpoint rule. Equality at M=2 forces each carrier to have only one private color and hence a single private site. Such a color cannot be used by an old vertex, leaving no colors for the 18 vertices on the carriers.

Use the [local interpolation and uniqueness lemmas](PRIVATE32.md). A carrier is saturated when its private sites span the three-dimensional cubic quotient modulo the old vertices. At most one is saturated. On every other carrier the private sites consist of a singleton, two sites, or a collinear family on an old chord.

**There is at most one exact AB site for each pair.** Otherwise adjoin two such sites and one private site on each of A,B. Use Peng and Wu, Lemma 6.3, to localize their cubic dependence with the old rows to the two faces. The intersection J contains at least two old vertices. Multiply the exposing equation of B by a quadratic separating the A-private site from A's vertices outside B. There are at most six such vertices unless A has nine vertices, when we use the positive quadratic of Peng and Wu. Thus the private coefficient vanishes, and likewise on B. In J, of dimension at most two, each of the two exact sites is cubically separable from the other and at most four old vertices. Indeed the line counts through the target are at most three other points, and the total at most five, so three independent families suffice. Correct the values on each side outside J by the opposite exposing form times a quadratic through at most seven old vertices there. This contradicts dependence.

A nonvertex on at least three carriers lies in the relative interior of an old edge. Its minimal face has dimension at most one, since a two-face in a four-polytope belongs to exactly two facets and the carriers are incomparable. Call such a nonvertex deep.

## Residues modulo three

Let K count residues of all sites modulo three, and $K_F$ those represented outside F. Reflection $z\mapsto-q-z$ through any private site q of F takes each occupied residue outside F to a missing one. Otherwise a lattice average of three sites would have empty pattern. Thus $K+K_F\le81$.

Let J count exact AB sites over all pairs, and E the number of old edges with deep integral midpoint. For a fixed F use $J_F,E_F$ for the counts outside F. On each ordinary carrier credit $g=1$. The possible saturated carrier will receive a separate credit g below. Then

$$
 K\ge32+\sum g+J+E,\qquad
 K_F\ge32-|U_F|+\sum_{B\ne F} g_B+J_F+E_F. \tag{1}
$$

Here are the details. A collision of distinct points in the same residue supplies two distinct nonvertex sites by trisection. They have exactly the common pattern, so this cannot be a two-carrier collision. First split residue classes to remove single-carrier collisions, accounting for the cost at their carrier.

* A singleton private family costs nothing. For two sites at most one pair of conflicting endpoints can be reconstructed from their trisections. Three or more collinear private sites lie on an old chord in the ordinary case. Keep only three consecutive private sites there. Every integral point in the open chord is private by the face rule. All conflicting endpoints are on this chord, and among the at most five retained points all three residues occur. Splitting these costs at most two. Thus private sites minus costs give at least one in every ordinary case.
* If A is saturated, all its nonvertex sites are private as proved below. For each collision of common pattern A, both endpoints lie in the affine flat of its private sites, by reversing trisection. Separate every point in that flat on A individually from every other point of its residue. No other carrier collision is possible involving a private site of A. If R residues occur in this flat and it contains u old vertices, the resulting net credit is at least $R-u$. This follows by splitting the points of the flat within each of their original classes, leaving all other points with one chosen point of that class.

In both operations splitting may keep all points outside the charged carrier in a single part of each original class. For a chord use this prescription on its retained points. Thus a split charged to F never increases the number of identifiers represented outside F. Truncation only decreases raw counts.

After refinement all private and exact AB sites have isolated identifiers. For old vertices keep one leader in each occupied old identifier. Any other old vertex there shares a deep edge with the leader. Move its payment to a point one primitive step along this edge. More precisely, if the two endpoints of a deep edge have equal raw residue the primitive length is a multiple of three. If there is also an integral midpoint it has the same raw residue. The points one primitive step from either end have two different residues distinct from that endpoint residue. Use one for the lost vertex payment when needed, and the other for the integral midpoint when needed. On any other deep edge the integral midpoint if present cannot share its residue with an endpoint. Deep interior identifiers from distinct edges cannot coincide after refinement, and the only old vertices that can share such an identifier are its own endpoints. This assigns distinct identifiers to all old vertices and all E midpoint payments. Each replacement lies on no additional carriers, so payments outside F remain outside F. This proves (1).

## Binary pairs and incidences

On each ordinary carrier reserve all private colors. Use u for the number of singleton families, and x,y,z for the numbers of two-color families with respectively 0,1,2 old vertices in their private colors. Those are all possibilities by the line cap. In the **remaining** colors the respective bounds on numbers of old pairs centered privately on one such carrier are

$$
 4,\quad6,\quad5,\quad3.
$$

For one center this is a matching. With two centers the off-axis partners occupy two parallel lines exchanged by reflection. Each has at most two vertices. The resulting components are paths on at most four vertices since alternating two reflections translates by a nonzero vector. With an old axis vertex each off-axis component has at most three vertices by the plane cap. With both old axis vertices it has at most two, even for arbitrarily many centers. The last case therefore permits at most three pairs off the axis if the two matching old vertices are reserved. If there are two old axis vertices of which just one is reserved, the remaining one has no on-axis partner. For zero reserved vertices an on-axis pair uses two vertices for one edge. These facts give the four bounds. In particular, for a collinear family with at least three sites the two chord endpoints each match a private color since consecutive interior points use both colors of the line.

Let a remaining color have s vertices with total carrier degree d. At s at least two all degrees are positive by the midpoint rule. Two degree-one vertices force the same carrier and, with any third vertex, three noncollinear private midpoints. A single degree-one vertex with three partners already forces three noncollinear private midpoints. Thus in the ordinary case $d\ge 2s-2$ always, with $d\ge5$ at three and $d\ge2s$ at four or more.

If $x+y=0$, each vertex of a remaining color has at most one private partner per carrier. Consequently at $s\ge3$ all degrees are at least two. A degree-two vertex AB has at most three partners, one each at a private midpoint on either side and one at the unique exact AB site. Hence $d\ge3s$ for $s\ge5$. At four, $d\ge9$. Indeed if all have degree two then their two-element patterns are pairwise intersecting. A repeated AB leaves no room for a third vertex. Another AB would need another exact midpoint, and a different pattern would require two private partners for its vertex on the common carrier. Four distinct patterns must form a star, again giving multiple private partners.

## No saturated carrier

Here $m=M=u+x+y+z$. Set $t=y+2z$, $k=16-m-x-y-z$, $n=32-t$. The k remaining colors have sizes summing to n. Put $p=\sum\binom{s}{2}$ and $h=4u+6x+5y+3z$. At least $p-h$ pairs have nonprivate midpoints. Each exact AB site accounts for at most two by the plane cap, and each deep edge for one. Averaging (1) over F provides $2-2/m$ per exact AB site and at least one per deep edge. Thus

$$
 (m-1)(p-h)\le m(27-2m),\qquad
 t+\sum d\le9m .
$$

In particular $9m\ge t+2n-2k\ge32$, so $m\ge4$. The integer check below rules out these inequalities with the stated degree bounds.

## One saturated carrier A

Each other carrier B has seven or eight vertices and at most one vertex in A. Indeed express its interior private site's cubic row through the old rows and A's private rows. Localize to A,B. Multiplying the exposing form of A by quadratics gives a quadratic representation on the vertices of B outside A. The interpolation lemmas imply the assertions. So A has only private nonvertex sites. The singleton bound on B improves to **three pairs**. Four pairs would use eight vertices. Translate the interior site to zero. The four direction vectors of the pairs have any three independent by the plane cap. For each vector there is a product of two linear forms zero on the other three and nonzero there. Testing the quadratic representation against these products forces each pair's coefficient sum to be zero, impossible for the constant function.

Let c,t' count private colors on A and old vertices in them, respectively. Let h' bound the pairs on A in remaining colors. Let e be the permitted total deficit from $d\ge2s-2$. We use the following rows according to the dimension r of A's private sites. Saturation requires at least three sites.

| r | c | t' | h' | g | e |
|---|---|---|---|---|---|
| 1 | 2 | 0 to 2 | floor((9−t')/2) | 0 | 0 |
| 2 | 3 or 4 | 0 to 1 | floor((12−t')/2) | −1 | 1 |
| 2 | 3 or 4 | 2 to 4 | floor((9−t')/2) | −1 | 0 |
| 3 | 4 to 8 | 0 to c−1 | floor((9−t')/2) | −5 | 0 |

The private sites span at least r+1 distinct residues modulo three by the minimum-volume argument, using trisection in place of bisection. Subtracting the old flat caps 2,4,9 gives g. For a line or plane all matching vertices lie in that flat. In dimension three use the private plane and unused-color lemmas of [PRIVATE32](PRIVATE32.md).

Any three old vertices of one color on A have a triangle of private midpoints. Its plane contains those vertices, impossible when r=1 or 3. At r=2 at most one remaining color can supply a triangle, and only when $t'\le1$. Four old vertices of one color there are impossible. Otherwise take three of them and their side midpoints, the fourth vertex, and one further distinct midpoint. The fourth vertex supplies three midpoints of which at most one can duplicate a midpoint of the triangle, by the line cap or by comparing opposite diagonals. No five of the eight points lie on a line. With two vertices on the line only their own midpoint and possibly the opposite midpoint can join them. With one vertex the three midpoints incident with it are off the line, and with no vertices only four midpoints are available. Each seven are therefore cubically independent by the three-family criterion. A cubic relation on eight would have full support and make the quadratic evaluation space orthogonal to the three-dimensional affine evaluation space under its diagonal pairing. This contradicts quadratic rank six on the first triangle and its midpoints. Correcting off-plane old values by a plane equation times quadratics now gives at least four additional cubic dimensions, impossible.

Thus pairs within A are disjoint except for at most one triangle in the indicated row. This gives h'. A failure of $d\ge2s-2$ requires at least three degree-one vertices of one color. They can occur only on A by the ordinary private-site restriction, and the triangle argument proves the discount e.

Write $m=M-1=u+x+y+z$ for the number of other carriers. Put $t=t'+y+2z$, $k=16-c-m-x-y-z$, $n=32-t$ and $h=h'+3u+6x+5y+3z$. Now use (1) **at A only**, so all nonprivate midpoint payments count twice. We get

$$
 p\le h+26-g-2m,\qquad 2n-2k+t-e\le8m+9 .
$$

The latter implies $m\ge3$ since its left side is at least 31. For the remaining test, balancing the k color sizes minimizes p by the usual single-unit exchange.

## Exhaustion

[The checker](check31.py) has [this output](check31.log). It enumerates the nonnegative counts of ordinary families and all displayed exceptional rows. A negative k or positive n with k zero is impossible. In the ordinary case, after the coarse incidence and pair bounds it enumerates every remaining nondecreasing size list, pruning only by balancing. The columns are m, number of family profiles with available colors, number of size lists, survivors using the weaker degree estimates and survivors using all degree estimates. Only 25 lists reach the last test and none pass. In the saturated case the columns are dimension, profiles with available colors, survivors of incidence, and survivors of the balanced pair count. All 3,984 incidence survivors fail. Run from this directory with

~~~sh
set -eo pipefail
python3 -B check31.py | diff - check31.log
~~~

This excludes 32 subject to the geometric and interpolation arguments. The conclusion is hereditary. It leaves the exact values in both dimensions four and five open.

## Short proof of the arithmetic in Lean

The [Lean file](../lean/TetraStereo/Combinatorics/TernaryThirtyOne.lean) works directly on finite sums. Its hypotheses end at the displayed geometric budgets. It does not import the result of the Python computation.

For all color sizes $\binom{s}{2}\ge3s-6$. In the ordinary case the weaker degree bounds give $\binom{s}{2}+3d\ge11s-15$, and for $x+y=0$ the stronger ones give $\binom{s}{2}+d\ge6s-9$. Check the integers up through four directly, then use the tangents to the pair count at five and six. The first inequality and incidence force $5\le m\le7$. In that interval $p-h\le36-3m$. The other two inequalities rule out every remaining case in combination with the first.

In the saturated case the incidence bound implies $m\ge5$. The pair tangent gives $5m+6c-3t'-h'+g+3x+y\le26$. Every exceptional row has $6c-3t'-h'+g\ge3$, a contradiction.

[Build record](../evidence/TernaryThirtyOne.log) · [Independent kernel replay](../evidence/31-replay.log)
