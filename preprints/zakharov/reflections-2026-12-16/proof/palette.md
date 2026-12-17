# A ternary representative for every vertex outside private colors

For a separate construction on selected colors, see [the verified Hall argument](MATCHING.md). Extending it to all the colors used below remains a written step.

**Written lemma, 16 December 2026.** Let X be a five-coordinate integral unit configuration. Count sites among all ordinary lattice points of its convex hull, including those failing the intrinsic face test. Suppose every nonsingleton maximal support has at least one private site. Assume the number of sites carried by exactly a given pair of supports is at most two, and at most one if either support has more than one private site. Let n count vertices and M count nonsingleton maximal supports. No assumption on total normal rank is needed.

A binary color is a residue modulo two. A private color is a binary color containing a private site. Call a lattice point admissible here when it is a convex combination of the original vertices with all coefficients having power-of-three denominators. Each vertex is admissible. This condition is preserved by further convex combinations with such denominators whenever their result is integral.

We can assign each vertex x outside private colors a lattice point p(x) such that

* the residues of all p(x) modulo three are distinct,
* every p(x) is admissible and outside private colors, and
* every carrier of p(x) contains x.

The last property is decisive. If a private site q on F and two assigned points have residues forming a ternary line, both original labels belong to F. No residue assigned here is the residue of a private site. In fact if a nonprivate-color lattice point matches a private site modulo three, their integral open trisection of the same binary color as the point is private, a contradiction.

## Consequence at 123 with unique private sites

Suppose each nonsingleton maximal support has exactly one private site. Its binary color contains no other lattice point, since their midpoint would be a second private site. The n assigned points and the M private sites together occupy n + M distinct residues. Fix any private site q on F. In the 243-element ternary space, the involution taking r to −q−r has only q fixed. Among k selected residues including q, at least k−122 disjoint pairs are exchanged by the involution. Their two representatives and q have integral centroid. Its nonempty carrier pattern is contained in the singleton pattern of q, so both representatives lie on F. Neither can be a private site of another carrier. Thus **F contains at least 2(n + M − 122) original vertices**. The existing upper bound of 33 per support gives M ≤ 15 at n = 123. In particular the written rank-five unique-private case with its separate lower bound M ≥ 16 is excluded. The representative lemma and this application are written arguments pending verification.

## Support facts

A lattice point's pattern I(p) is the set of maximal supports containing its representing vertices. Here one may include the singleton maximal supports. Since each maximal support has a nonnegative affine exposing form vanishing exactly on that face, the pattern is independent of the representation. The pattern of a positive convex combination of points is the intersection of their patterns. Every convex combination considered below that is integral has a nonempty pattern. A site is a nonvertex, private at pattern size one and a pair site at size two.

The rank of a pattern is the linear rank of its exposing forms on the six-dimensional homogenization. Every three distinct forms are independent by normalizing them at a fixed interior point and exposing each by its full marker. Patterns and intersections are closed under the span of the forms. In particular an intersection of the same rank as one of its constituent patterns equals that pattern.

Write X(R) for all vertices on every support in R. Their affine dimension is at most 5 minus the rank of R. Thus X(R) holds at most four vertices at rank three, two at rank four and one at rank five by the unit configuration flat bounds. The common face is their convex hull. When a rank-four pattern R is the intersection at two distinct points, their common face is a segment. Its endpoints are the two vertices of X(R), and every interior point has pattern exactly R.

## Remove easy binary colors

A private site on a support with only one private site, or a pair site on two such supports, is alone in its ternary residue among all lattice points of the hull. Otherwise the two interior trisections to a different point of the same residue have the same nonempty pattern contained in that of the site. A singleton violates private uniqueness there. A pair, together with the site itself, violates the pair bound.

Consider any color containing an **admissible** pair site r on F and G, both having unique private sites. This color cannot be private. A private site matching r in color would belong to F or G by the midpoint property, and its midpoint with r would be a second private site there. Choose one such r per color. At most one vertex of this color belongs to both F and G, since its midpoint with r gives a second site on precisely this pair. Assign this vertex, if present, the pair site r itself. Every other vertex of that color has a private midpoint with r. Such a vertex x is alone in its ternary residue among all lattice points. If y is a different point of the same residue, replace x in the midpoint by (x + 2y)/3. This preserves color and still uses x with positive weight, producing a different private midpoint on the same support. So these other vertices are assigned themselves.

The assignments so far use globally isolated ternary residues. Call the remaining nonprivate colors **clean**. From now on, every point used for matching or testing collisions is required to be admissible, including the points defining the sets A_R below. The bounds on numbers of sites still concern all lattice points.

Two distinct admissible points x,y of clean colors that coincide modulo three have common pattern R of rank three or four. Indeed their trisections are integral and admissible with colors of the two endpoints, and both have pattern R. A singleton would make the colors private. A pair would force both its carriers to have unique private sites by the assumed pair bounds, contradicting cleanness. Rank five would force x = y. Furthermore, divide the segment into 3^a equal pieces with a maximal among exponents giving integral pieces. The two points one piece from the endpoints have the clean endpoint colors in reverse order and two different residues, both different from that of the endpoints. They are admissible nonvertices of exact pattern R.

## A local count on a rank-three intersection

Fix any subset S of the clean vertices. Write Z_R = S ∩ X(R), and let A_R consist of the residues of clean nonvertices of exact pattern R. Only use rank-three R arising as intersections on segments between two different clean lattice points of the same residue. Each residue in A_R is available to every vertex in Z_R. If any clean point matches this residue, its pattern contains R by the rank-three collision bound and closure under span. Thus distinct rank-three patterns have disjoint sets A_R and any occurrence of these residues among S must be inside Z_R.

We claim that

    |A_R ∪ res(Z_R)| ≥ |Z_R|.

The clean colliding segment supplies two distinct residues in A_R. There are at most four vertices in Z_R.

If any residue in A_R matches a vertex of Z_R, join the corresponding nonvertex to that vertex. The two interior points from the preceding construction and the nonvertex endpoint are three clean lattice points of exact pattern R, on one line and representing three distinct residues. It remains to handle four vertices in Z_R with just those three residues in the union. Choose one of the four outside the line, which exists by the line bound. Replace its position u by (u + 2p)/3 using the point p on the line representing its current residue. Each replacement preserves integrality and color, and yields a nonvertex of exact pattern R. Under the supposition that the union still has size three, we can repeat. Yet an integral affine functional vanishing on the line and nonzero at the starting vertex has its value divided by three at each step. This is impossible.

If no residue of A_R matches any vertex of Z_R, the only possible failure is four vertices with one residue and just two residues in A_R. These four form a convex quadrilateral on the common face, since the entire common face holds at most four vertices. The open diagonals have exact pattern R because they meet its relative interior and R is realized on the common face. Take the two points of distinct interior residues on each diagonal by the earlier construction. At least three different nonvertices result since the diagonals intersect at just one point. If only two residues occur, two of these nonvertices coincide modulo three. Joining them supplies a third residue in A_R by the same construction. This proves the claim.

It follows that the number of new residues in A_R, outside the residues of S, is at least |Z_R| − |res(Z_R)|.

## Charging every lost residue

For each residue represented in S, join its vertices by a tree. The resulting forest has exactly |S| − |res(S)| edges. We pay for every edge with a new residue available to some vertex of S.

* If the endpoints' common pattern has rank three, charge the edge to this pattern.
* At rank four the two interior points constructed earlier have exact common pattern F and new residues relative to their endpoints. Choose one of these interior points for each rank-four edge. If its residue is absent from S and different from every other chosen rank-four residue, use it to pay for that edge. Otherwise it coincides with the residue of a vertex in S or of a different chosen point. These two points are distinct. The other point cannot have pattern containing F, since the common face at rank four contains only its two endpoint vertices and no other rank-four edge can have that same pattern. Their common pattern R therefore has rank three. Charge this edge to R, which contains both endpoints in X(R) because R is a subset of F.

A chosen rank-four residue used directly might also lie in some rank-three set A_R. In that case charge it to R instead, which contains both endpoints in X(R) by the same argument. The remaining direct payments and all the A_R are disjoint.

For any fixed rank-three pattern R, all edges charged there lie in the forest induced on Z_R. Since edges only join vertices of one residue the total charged there is at most |Z_R| − |res(Z_R)|. This is paid by the local count.

In fact take S to be the whole set of clean vertices and root each tree arbitrarily. Retain every root as its own representative. For each other vertex assign the point paying for its edge to its parent. Every such point has pattern contained in the intersection of the patterns of the two endpoints. At rank three this follows from membership in A_R, and for direct payments it holds by construction. The roots, the trees and the allocation within any one set A_R are free choices. This proves the assertion constructively.

## The borderline of fifteen uniquely marked carriers

Assume n = 123, M = 15, with exactly one private site per carrier and at most 33 vertices on each carrier. We show that these assumptions contradict the cubic interpolation input used in the [ternary argument](saturation.md). This step uses neither a lower bound of sixteen on M nor a particular total rank of the normal forms.

With 138 chosen residues, every carrier F has at least sixteen disjoint opposite pairs at its private site q. Their two representatives sum to 2q by private uniqueness. Each such representative is alone among all lattice points of the hull in its residue. Otherwise substituting any different point of its residue in the centroid would give a second private site on F. Thus among the vertices on F **at most one** can have a representative outside F or a representative not alone in its residue.

First we can keep all the original vertices of nonclean colors as themselves. To see this, suppose such a vertex x was assigned the pair site r on A,B. If the residue of x already occurs in the palette, let p be its representative. This point p is distinct from x and cannot be any private site or any of the assignments of the nonclean colors, all of which are alone in their residues. Thus p is clean. The pattern I(x) ∩ I(p) contains at least two carriers by trisection and private uniqueness. On each such carrier F, the owner of p belongs to F and cannot participate in an opposite pair there. Therefore x's representative r must belong to F as well. This forces I(x) ∩ I(p) to equal the pair A,B. But both trisections are then admissible pair sites on A,B, one in p's color, contradicting cleanness.

It follows that x's residue is absent. We can replace r by x and repeat this argument for the next replacement, provided the nonclean representatives stay alone in their residues. Indeed any absent residue that is not alone could be adjoined to the palette. It would raise the number of required pairs to seventeen at every private site, while no pair could use the added residue. That would require 34 original vertices on each carrier. Thus every absent residue represented by a lattice point of the hull is alone, as required.

Now consider a class of at least two congruent clean vertices. If any carrier F contains two of these vertices y,z but misses another x, choose z as root and x as the parent of y. The root is not alone in its residue and y's representative misses F. This contradicts the one-vertex allowance on F. Hence each carrier containing two members contains the whole class. The intersection for any two members has rank at least three, so the whole class has at most four members. Moreover no carrier can meet two different repeated classes, since we could choose both roots on that carrier.

Take any carrier F. At most three of its vertices have been replaced, since the sole repeated class it might meet has size at most four. Hence at least thirteen of its sixteen opposite pairs consist of original vertices. This contradicts the [bound of eleven](saturation.md#cubic-contradiction) from cubic interpolation. This argument, like the representative lemma, is a written proof pending verification.
