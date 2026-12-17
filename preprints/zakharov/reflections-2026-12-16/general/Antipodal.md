# Constraints on eleven opposite pairs in dimension four

**Exploratory written argument.** This reduction needs independent verification and is not used in the centered theorem. Use the standard interpolation and localization inputs in [Peng and Wu, §§2,6](https://doi.org/10.5281/zenodo.25066650), and the opposite-prism bound of twenty in [the signed-prism result](../plane/TWENTY.md).

Suppose a rational unit configuration X consists of 11 pairs ±x in four dimensions. Normalize the generated affine lattice. Its center cannot belong to this lattice by the unit condition. Coordinates centered at zero are rational. Take a maximal marked face F, a proper face maximal with a nonvertex lattice site in its relative interior. At least one exists by parity on the 22 vertices. Write m for its number of vertices and q for a lattice point in its relative interior.

**Claim.** Every such face has seven or eight vertices. If it has seven, q's quadratic evaluation vector on its three-dimensional affine span belongs to the span of its seven old quadratic rows. In particular a marked facet with seven vertices and a width-one reading on its old vertices is impossible.

## Even contraction

The 22 cubic evaluation rows on X are independent by the usual two-free contraction bound of 20 in case of dependence. Adding opposite rows cancels odd monomials. Therefore the even quadratics, including constants, of dimension 11, interpolate the 11 opposite pairs bijectively. Adjoin ±q to X to obtain T. Their pair row gives a unique relation h on the 12 even-quadratic rows, normalized to one at q. Use the same value on both members of each pair. Then h annihilates cubics.

Write Y for the vertices of F together with q, and choose one representative x of each of the t=11−m pairs exterior to ±F. If the row of q is independent of the old quadratics on F, then some exterior coefficient of h is nonzero. This follows because restrictions of even quadratics to F include all quadratics there, by homogenizing with a linear form L=1 exposing F. Suppose such a coefficient is nonzero.

For all sufficiently large primes the only mixed p-term zero sums on T are confined to Y or −Y. Indeed a sum involving q expands to a normalized lattice average with a representation using every vertex of F. By maximality it stays in F. The same applies to −q. For tuples on X use the unit property. By symmetry the two-free contraction against p−2 copies of h is an even polynomial P(U+V) of degree ≤4. The one-free contraction is constant 1, determined at the exterior point with nonzero coefficient, so all exterior entries are nonzero. We have the following identities.

* P(x+y)=δ_xy/h(x) for an exterior x and any y in T.
* P(v−w)=0 for v,w in Y.
* For every function f affine on Y and on −Y separately, unrestricted on the exterior, one has Σ P(y+z) h(z) f(z) = f(y) summing over T for y in T. This follows by summing f on each zero-sum tuple and symmetrizing the contracted p−1 slots.
* For each global linear f this last identity holds as a polynomial in y. Indeed h annihilates cubics, so the output is linear, and the labels span.

These finitely many linear constraints on P, using rational bases for the indicated functions, hold over the rationals by reduction at arbitrarily large primes. Work over the reals. The top quartic G is concise, meaning no nonzero directional derivative is identically zero. In the last identity the whole linear output comes from G. For an exterior x, the odd polynomial P(x+y)−P(x−y) separates its pair among the signed representatives. The exterior vectors are linearly independent if F is a facet. A dependence would combine these odd polynomials into a linear form vanishing on Y, which spans the four-vector space. Their evaluations forbid this.

The odd functions affine on Y have dimension t+dim F+1 and are reproduced by the third identity. On odd inputs its output lies in the span of the four linear forms and four first derivatives of G. Thus t+dim F+1≤8. For m≤6, the quadratic row of q is always independent, since the m vectors v−q for old v have at most 2,4,6 members in dimensions 1,2,3. The two-family independent partition therefore gives two affine separators whose product isolates q. The inequality m≥dim F+4 contradicts m≤6 with the line and plane caps. A nine is impossible by the cited opposite-prism result since −F is the reflected parallel nine. This leaves only seven and eight.

## Seven old vertices

Suppose m=7 and q's quadratic row is independent of the old rows. Now F is a facet and the four exterior representatives form a basis. Put H=ker L. Write the points of Y as q+v, v∈H. The eight evaluations of quadratics on Y are independent. Indeed any seven old rows are independent by separating each old vertex from the other six via the same two-family partition. Consequently the space W of homogeneous quadratics on H which agree with an affine function on these eight v is two-dimensional. No nonzero positive semidefinite form belongs to W. To see this use v=0 and the strictly positive convex representation of zero by the other seven v, which span H.

For an affine dependence u on Y the polynomial B(Z)=Σ u(y) P(Z+y) has degree ≤2. It vanishes on the exterior points and on −Y. Its odd part is linear and vanishes on the exterior basis, hence zero. Thus B also vanishes on Y and is identically zero by even quadratic interpolation on X. Taking the degree-two part shows that every second derivative of G, restricted to H, lies in W. Equivalently every coefficient of the quadratic in Z given by the polarization G(Z,Z,v,v) belongs to W as a function of v. The translation by q does not change the conclusion because u annihilates affine functions.

Decompose

    G(sq+v) = G4(v) + s G3(v) + s² G2(v) + s³ G1(v) + s⁴ G0.

Every second derivative of G4, every first derivative of G3 and G2 lie in W. If G4 or G3 is nonzero, there is a nonzero homogeneous cubic on H whose derivatives lie in W. Their span cannot be one-dimensional since that would give a square. It is two-dimensional, so the cubic depends on only two variables and every form of W is a binary quadratic in those variables. The strictly positive convex weights above give a positive definite second-moment matrix on these two variables annihilating W. Change the two coordinates to make this matrix scalar. The two forms are then the trace-free binary quadratics, spanned by the real and imaginary parts of z² in a complex coordinate z. All nonzero G4,G3 depend only on these two variables and are harmonic there by differentiation. In particular a nonzero G4 is the real part of a nonzero multiple of z⁴, and similarly for G3 with z³.

If G4 is nonzero, P(y+x)−P(y−x)=0 on Y for the four exterior basis vectors x. Thus every first derivative of G agrees on Y with a linear form, by expansion. For directions tangent to H, the lower-degree terms contributed by G3,G2,G1 on the slice s=1 are affine there by the definition of W. Therefore both z² and z³ agree with complex affine functions on the eight v.

This is impossible. If z² is affine in z and its conjugate alone, the possible z number at most four. Indeed z²=a+bz+c conjugate(z), and if c≠0 elimination using its conjugate gives a quartic. At least four z occur among the seven old points by the line cap. A duplicated z forces the z³ affine reading to ignore the third real coordinate as well. But 1,z,z²,z³ are independent on four distinct z and cannot all lie in the three-dimensional span of 1,z,conjugate(z). Otherwise the third real coordinate is determined by z and its conjugate using the z² reading, so all eight z are distinct. All affine readings lie in the span of 1,z,conjugate(z),z². Express z³ in this span. The conjugate term must be present, giving conjugate(z) as a cubic in z. Its square is also in this same span because the z² reading can be conjugated. A genuine degree-six polynomial would then agree with one of degree at most three on eight distinct points.

Suppose next G4=0. Then P vanishes on H. The remaining quadratic part there vanishes on all differences of Y including the differences from q, hence vanishes by polarization. Write P=L(D+B) for a homogeneous cubic D and a linear form B. For each exterior x, |L(x)|<1. For y in Y divide P(y±x)=0 by L(y±x) and subtract. This gives

    ∂_x D(y) + D(x) + B(x) = 0.

Because the four x form a basis, every first derivative of D is constant on Y. Adding the two expansions instead gives

    ∂_y D(x) + D(y) + B(y) = 0.

Since Y spans, each first derivative of D is constant on the four exterior representatives as well. These derivatives are even quadratics. On X they have at most two blocks of values, one common value on the facet and its negative, another on the other pairs. By injectivity of even quadratic evaluation their span as polynomials has dimension at most two. Thus the kernel of v ↦ ∂_v D has dimension at least two. It meets ker L in a nonzero direction killing G=L D, contrary to concision.

This proves the claim for seven. A width-one reading taking values zero and one on the vertices would give a quadratic separator by multiplying the reading and its complement since q is interior.

## Open cases

The argument has not excluded an eight-vertex face or a seven-vertex face whose interior marker lies in the quadratic span. It does not yet lower the eleven-pair bound.
