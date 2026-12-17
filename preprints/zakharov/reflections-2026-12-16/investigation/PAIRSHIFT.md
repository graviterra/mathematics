# A translated triangle obstruction for exact pairs at 121

Assume the localized rank and old interpolation inputs of THREEFLAT.md. Let A,B be distinct carriers and Q the full family of exact AB sites. Every old vertex of the intersection is an old vertex of A. The private sites of A and Q together add at most five quartic dimensions on A. No other carrier pattern is allowed as an added site in the following argument.

**Claim.** If Q has at least four sites, a noncollinear triangle of its sites has no translate consisting of three private sites of A. The same holds on B.

Suppose the triangle and translate are present. In affine coordinates on their three-flat J they are the six points

    (x,y) = (0,0), (1,0), (0,1)     at each z = 0,1.

The shift is transverse to the triangle since the exposing form of B is positive at the translated sites. Their six classes obey a quartic relation on A. First, there is no relation whose old terms all lie in J.

Indeed, in J no line through these sites contains three new points and a plane has at most four new points. This follows by slicing the two parallel triangles. Including the old points gives at most four on a line and eight on a plane. For a relation on m old and k new terms, quadratic isotropy gives m ≤ k+2 as in THREEFLAT.md. Four-group separation excludes a support of at most thirteen. Thus all six new terms and eight old terms occur, and all fourteen quadratic evaluations have rank seven.

The quadratic evaluations on the six new points have rank six, as witnessed by 1,x,y,z,xz,yz. Their vanishing quadratics have basis

    x(x−1), y(y−1), xy, z(z−1).

At each of the eight old points the four values are therefore proportional to a common fixed vector (a,b,c,d), with nonzero scale. Indeed the common zero set is precisely the six new points. If c is nonzero, division gives x−1=(a/c)y on every old point, impossible by the plane cap. If c is zero but a is nonzero, all old points have y=0, likewise impossible. Similarly for b. If a=b=c=0 all old points are on the same three lines parallel to z, which hold at most six old vertices. This excludes a localized relation without requiring the six new points to be in the hull of the eight old ones.

A nonlocalized relation forces the old set U of A to span four-space. Contract by a defining form of J on A. This gives a nonzero cubic relation on U, so it has full support and U misses J. Adjoin the fourth exact site r. If r is outside J, the boundary supplement in proof/FIVE.md gives a cubic separator of r from U. Multiplication by the defining form of J separates r from U and the six sites. This is impossible since the latter six add exactly five dimensions, by injectivity of contraction into the one-dimensional space of cubic relations. If r is in J, two independent relations are now required. One contracts to zero, so all its old terms vanish, leaving a relation on just seven new sites. No line contains more than three of those, so four-group separation applies. This completes the proof.

## Binary consequences

For q in Q take all r in Q such that 2r−q belongs to the original hull. A supporting equation shows each such endpoint belongs to A and B. If these r together with q are noncollinear, the binary color of q is not a private color. Otherwise a private site p of that color must belong to A or B by the midpoint rule. Take p private on A. The points (q+p)/2 and (2r−q+p)/2 are all private on A. They are the forbidden translated triangle.

In fact for any lattice point x matching q in color and lying in A but not in B, the shifted midpoint (q+x)/2 is private. The other shifted sites (2r−q+x)/2 can be private only for r collinear with q along one line. Each of the other shifted sites must have a carrier C distinct from A,B containing both x and 2r−q. In particular x cannot be a degree-one vertex.

## Tetrahedra with all conflicts

Suppose Q is a tetrahedron of four sites and all six conflicts occur. By proof/AB/PAYMENT.md the intersection F has integral barycentric coordinates in these sites and contains the polytope D = 2Δ−Δ for their coordinate simplex Δ. In barycentric coordinates of sum one this polytope is the locus of negative mass at most one. Use the saturated lattice of A. Since F has dimension three, it has primitive integral height zero and A lies on the positive side. All private sites of A have **height one**.

For a private site p at height H≥2 consider the level-one section

    p/H + (H−1)D/H .

Every lattice point of this section is private on A, because it is a positive mixture involving p. Choose an integral origin at height one and identify its difference lattice with the barycentric sum-zero lattice of F. The fractional translation in the section amounts to requiring integer barycentric vectors b of sum H−1 and negative mass at most H−1 in one specified residue class modulo H. More explicitly choose any lattice origin z at height one. The lattice affine vector Hz−p has barycentric sum H−1 in F, and b is congruent to its coordinates. The lattice points are z+(b−(Hz−p))/H.

Write f for the representative with entries from zero to H−1. Its sum is H−1, 2H−1 or 3H−1. In the first case choose any i with f_i>0. The four vectors f+H(e_j−e_i) all have negative mass at most H−1. In the second case f has at least three positive coordinates. The vectors f−He_i for positive f_i are allowed. In the last case f has four positive entries. For any i,j distinct, f_i+f_j≥H+1 by the upper bound H−1 on each other entry. Hence all vectors f−H(e_i+e_j) are allowed. In all cases the section contains a translate of a signed coordinate triangle, up to reversing its orientation.

**Sign caveat and resolution.** The middle and last alternatives can give a reflected triangle rather than the translate used above. In the last alternative the choices not involving one fixed index give an ordinary translated triangle by taking complements in the other three indices. In the middle alternative the six-site obstruction applies to a reflected triangle as well. After choosing the origin and z direction, its coordinates are (0,0),(−1,0),(0,−1) at z=1. The vanishing quadratics are now x(x−1+2z), y(y−1+2z), xy, z(z−1). If c≠0, division gives the proper plane x−1+2z=(a/c)y. If c=0 and a≠0 or b≠0, the same plane obstruction as before applies. If only d≠0, the old vertices lie on the three lines (0,0,z), (1−2z,0,z), (0,1−2z,z), still impossible. The same four-group, contraction and fourth-point arguments remain valid. Thus H≥2 is impossible.

Consequently every lattice point matching an exact-site color outside F on A has height two. Its midpoint with the exact site is private on A. No matching vertex of degree one exists there.

The argument is written mathematics, with no Lean claim.
