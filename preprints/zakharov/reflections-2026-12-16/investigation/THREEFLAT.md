# Six extra sites on an intersection at 121 labels

These are written deductions. They use the coordinate and unit-set hypotheses, the external interpolation inputs and the localization assumptions in the 121-bound draft. No Lean proof or unconditional improvement of the population bound is claimed.

## Rank available

Use an old unit set X of size 121 in dimension five and its generated affine lattice. Let U be the old vertices of a carrier A, or of the intersection of carriers A and B. Denote by e_j the homogeneous evaluation row of degree j on the homogenized vectors (1,x). This amounts to interpolation through degree j. The following families Q add at most five quartic dimensions modulo the old rows on U.

* For U on A, take sites private to A and sites exact on the pair AB for a single fixed partner B.
* For U on the intersection of A and B, take sites exact on AB alone.

Indeed the old rank is 121 in an ambient quartic space of dimension 126. For any relation on X and Q, at least 121−2·32=57 old vertices are exterior to the selected carriers. Localization in GlobalInterpolation, Section 2, applies since the rank defect is at most five. Alternatively the dimension estimate for two faces in the earlier four-carrier note suffices. If there are exact sites, the old intersection is nonempty. Contract by a defining form of A. This leaves a cubic relation on the old vertices of B missing the old intersection. Full support in dimension four and independence below that dimension force the old coefficients outside A to vanish. For the second family also contract by a defining form of B, with the analogous conclusion.

## Three-flat circuit lemma

Let U be a unit set of at most nine old points in affine dimension at most three. Let T be a set of up to six distinct rational nonvertices in its hull. If there is a quartic dependence in U together with T, then there is a line containing six support points or a plane containing ten support points.

Keep only nonzero coefficients with m old and k new rows. On the support, quadratic evaluations are totally isotropic for the nondegenerate diagonal pairing defined by those coefficients, because products of quadratics have degree at most four. Their rank is at least m−1 by the interpolation bound in dimension three, so m≤k+2 and m+k≤14.

Suppose no such line or plane occurs. If the support has at most thirteen points, every target can be separated. Project all other homogenized vectors modulo the target. There are at most 4, 8 and 12 vectors in dimensions 1, 2 and 3 respectively. By the Rado–Horn partition criterion split into four independent groups, and for each take an affine linear factor vanishing on that group's old or new points and nonzero on the target. The product contradicts dependence.

The only remaining case has eight old and six new points, and the rank of all quadratic rows and that of the eight old ones both equal seven. These eight span three dimensions by the plane cap. No ninth old member is possible by full support of a quadratic dependence in dimension three. Consequently U is precisely these eight. Every new point lies in their hull.

For an interior new point, the interpolation duality and separation lemma in nextphase/note/rank-five/duality.md, with r=3, contradicts its quadratic row lying in the span of the old ones. For a boundary new point q take an affine facet equation L vanishing at q. Write β for a quadratic representation by the old rows and h for their fully supported quadratic relation. The vector βL annihilates affine functions. By the same duality it equals hℓ with ℓ affine. Thus ℓ vanishes on the old vertices spanning the facet and ℓ=cL. Subtracting ch from β leaves a representation on that facet. There are at most four old vertices on the facet, and any line through q has at most two. The same independent-group partition with two groups gives a quadratic separating q, a contradiction.

In fact the interior and boundary steps can be replaced here by one argument. In dimension three, multiplication by h identifies the four-dimensional affine evaluation space with its orthogonal complement since there are eight old points. Interior separation then follows from the cyclicity and sign argument in the cited lemma.

## Consequences for exact pairs

Suppose at least six exact AB sites occur. Among any six, either at least four lie on a line or all six are coplanar with four old points. This follows from the circuit lemma in their intersection, the line cap two and the plane cap four. In the latter case if no four sites anywhere are collinear, three additional observations identify the six.

1. There are three collinear exact sites in that plane. Its saturated planar lattice has only four binary classes. A pair of the same parity gives a third exact site, its midpoint, in the same plane.
2. Among the union of the six selected sites and the four old vertices there are ten points on a conic, possibly reducible. Indeed if there is no line with six points, any relation using a proper subset would be separable by the four-group argument. Thus all ten occur in the relation. Isotropy bounds the quadratic rank by five, proving the assertion. To ensure a collinear triple among the selected sites themselves one may choose six starting with the triple from observation 1. If there are more sites, applying the same ten-plane conclusion to any other selections through three noncollinear fixed sites puts all sites in that plane.
3. For the choice containing the triple the conic contains its line as a component. Thus the ten points lie on two lines with exactly five on each, since no line has six. Each holds exactly two old vertices and three exact sites. There can be no seventh exact site. Otherwise select six by dropping one site on the second line while retaining the first triple and adding the seventh. The same argument requires the original second line, since it still contains two old and two new points. This contradicts the assumption of no four collinear.

In particular if there is no collinear triple among the exact AB sites there are at most five. If there is no collinear quadruple there are at most six, with equality forcing the two old chords just described.

## A seven-site obstruction even without a convex-hull assumption in the slice

Let U now be the old vertices of a single carrier A. Suppose the combined private and exact AB family contains a three-dimensional affine copy of

    0, d, 2d, a, a+d, b, b+d

with d,a,b independent. This is impossible at quartic rank increment at most five.

Call the three-flat J. Its seven new sites admit at least two independent quartic relations with the old rows. If the carrier spans dimension four, contract by the equation of J in that span. The image is a space of old cubic relations of dimension at most one. If nonzero, full support shows no old point belongs to J. Yet one nonzero relation lies in the kernel, hence uses just the seven new sites, which is impossible by the four-group separation. Otherwise both relations are supported on J. In carrier dimension three this is automatic.

There are at most three new points on a line and five in a plane. To see the latter, use the three parallel lines in direction d. A plane containing that direction can include at most two of them, and any other plane meets each at most once. Together with the old caps this leaves the four-group separation valid on every subset of at most thirteen points.

Omit any chosen new site by combining the two relations. Isotropy and separation as in the circuit lemma force exactly six new and eight old terms, quadratic rank seven, and a quadratic dependence on these eight old points. There is no ninth old point of J by full support. Thus each of the seven new rows of degree two lies in the span of the same eight old rows. Here we do not assume any new point belongs to the hull of those eight.

In coordinates x,y,z along d,a,b, the seven new quadratic evaluations are independent. Use the three x-axis sites to determine the coefficients of 1,x,x², then the two sites on each of the other lines to determine the coefficients of y,xy and z,xz respectively. Their quadratic row span must therefore equal that of the eight old points. The quadratics y(y−1), z(z−1), yz vanish on all seven new sites, forcing the eight old points onto the same three parallel lines. The old line cap allows only six, a contradiction.

### Application to palette conflicts

Suppose q_j, q_i, q_k, q_l are affinely independent private sites of A. Write u_ij=2q_i−q_j. If u_ij,u_kj,u_lj all lie in the hull, none of the three can be an exact AB site for any B. Indeed if u_ij were exact AB its midpoints with u_kj and u_lj are integral nonvertices. They have pattern A or AB by the intersection rule. The four private sites, u_ij and those two midpoints are precisely the forbidden seven with q_j as origin, d=q_i−q_j, a=q_k−q_j and b=q_l−q_j.

When these four are the entire private family and all six unordered pairs have both possible extension points in the hull, no extension is a low-rank marker. A private extension would contradict affine independence, and an exact-pair extension has just been excluded. Consequently in the second palette any actual split has admissible endpoints and therefore two inactive trisections. With d active sites the net second payment is at least 4−binom(4−d,2).
