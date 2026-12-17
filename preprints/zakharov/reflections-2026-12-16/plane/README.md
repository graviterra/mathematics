# What survives a projection?

Take a finite set of integer points. Call it **unit** if there is no subset of at least two points whose strictly positive rational average is an integer affine combination of that same subset. Signed integer coefficients are allowed on the second side and must sum to one. Write L(d) for the greatest possible size in dimension d. This test is intrinsic to the chosen points. An injective rational affine change of coordinates preserves the equalities defining the test. This lets us clear denominators whenever needed.

## One direction, with arbitrary lengths

For any finite family of disjoint parallel chords, keeping just the endpoints, the following are equivalent.

* The endpoints form a unit configuration.
* The points obtained by folding each chord to a single point in the quotient form a unit configuration, indexed by the chords.

The endpoints in each pair are required to be distinct. If chords come from a larger unit set, parallel pairs are automatically disjoint. Three collinear points would violate the test, since the middle one is an interior average that can also be given positive weight itself. For standard coordinates let u be an integer direction with nonzero k-th entry. The quotient can be taken as the d coordinates uₖ xⱼ − uⱼ xₖ for j ≠ k.

The nontrivial direction uses large primes. A unit set reduces for every sufficiently large prime p to a set with only constant p-term zero sums, allowing repetition. Conversely, a bad average gives a nonconstant p-term zero sum for every sufficiently large prime. Indeed if its positive weights are aᵢ/m and its signed weights are bᵢ, use ⌊p/m⌋aᵢ + (p mod m)bᵢ copies of each label. These are positive for large p. They sum to p, and the vector sum is p times the signed average.

Lift any projected p-term zero sum using one endpoint at each occurrence. The residual sum is parallel to the common direction. Switch endpoints independently. In the pivot coordinate each occurrence offers a nonzero increment. Any nonempty proper subset of the prime field gains at least one element when united with a nonzero translate, since that shift generates the field. Thus p−1 switches already suffice to realize any correction. The projected sum lifts to an actual zero sum, so it had to be constant.

In the reverse direction a bad average would project to a bad one unless it stays on one chord. On that chord the normalized coordinate is either zero or one. Its strict average cannot be integral.

**The maximum number of parallel chords in d+1 dimensions is exactly L(d), even with any prescribed nonzero integral height differences.** Take a maximum unit set and replace each point with its prescribed pair of heights. In dimension four the maximum is nine.

[Choice lemma](../lean/TetraStereo/Combinatorics/TernaryChoices.lean) · [Prime projection](../lean/TetraStereo/Combinatorics/TernaryParallel.lean) · [Obstruction for all large moduli](../lean/TetraStereo/Combinatorics/TernaryRecurs.lean) · [Upper bound](../lean/TetraStereo/Combinatorics/TernaryCollapse.lean) · [Equivalence and attainment](../lean/TetraStereo/Combinatorics/TernarySharp.lean)

## Two directions, with arbitrary shapes

**Planar sum theorem.** In the plane over a prime field, take p−1 sets of four points each. No three points within any one set are collinear. The sets may differ or repeat. Form the sums obtained by choosing one point per set. At most one point of the plane is missing. Equivalently, one final choice between any two distinct points makes every sum possible. Indeed, if x and y were both missing, adding {0,x−y} would still miss x.

This is sharp for every odd prime. Take p−2 copies of the unit square's corners, giving {0,…,p−2}², and one diamond {(±1,0),(0,±1)}. Only (−1,−1) is missing. For p=2 a single four-point set is already the whole plane.

### The coefficient test

Suppose a target is missing even with a final two-point choice. Assume p odd. Choose linear coordinates so that this last segment is vertical with difference (0,1). Put a field weight on each alternative in each slot. A slot of order d has all moments of total degree below d equal to zero. For d=0,1,2 define its leading form as

    Σᵥ weight(v) (v₁ X + v₂ Y)^d / d!

Use total order 2p−2 over the slots. The coefficient of X^(p−1)Y^(p−1) in the product of the leading forms must be zero. To see this, sum the product of weights times the indicator

    (1 − (Σ v₁ − target₁)^(p−1)) (1 − (Σ v₂ − target₂)^(p−1))

over all independent choices. This indicator vanishes everywhere by hypothesis. Every term with too low degree in some slot vanishes by the moment conditions. Thus only the top bidegree survives, with each slot contributing exactly its order. The multinomial formula gives the stated coefficient times (p−1)!², a nonzero multiplier.

On each quadruple choose its nonzero affine dependence as weights. The order is two and the leading form Q is nondegenerate. For a direct check send the points by an affine change to 0, e₁, e₂, (a,b). The weights are a+b−1, −a, −b, 1. Twice the leading form has matrix determinant ab(1−a−b), nonzero by the hypothesis. Vanishing mass and first moments make translation irrelevant. The linear change acts by congruence. Consequently f(z) = Q(z,1) has degree one or two and every root is simple. A quadruple can also realize any linear form with order-one weights, by taking linear combinations of differences. The segment realizes Y, or the constant 1 by putting mass on one endpoint.

Write P = ∏ fᵢ and Pᵢ = ∏_{j≠i} fⱼ. First use all quadratics and the constant 1. Then for any i replace Qᵢ by X or Y and use the segment's Y. Missing the target forces

    [z^(p−1)]P = 0,
    [z^(p−2)]Pᵢ = [z^(p−1)]Pᵢ = 0   for every i.

### The impossible derivative

The degree of P is between p−1 and 2p−2. The first vanishing excludes degree p−1. Split P = z^p A + B with deg B < p. Thus A is nonzero and has degree below p. Split Pᵢ the same way. Its low part has degree at most p−3 or is zero. Multiplying that part by fᵢ cannot reach degree p. By uniqueness of division **every fᵢ divides A**.

The product rule now gives P dividing AP′. Hence P divides AP′ − A′P = AB′ − A′B. The latter has degree less than deg P, so is zero. Cancel a common divisor from A and B. Each remaining polynomial divides its own derivative by coprimality. Those derivatives vanish, and degree below p forces constants. Thus B = cA. But P = (z+c)^p A would have a root of multiplicity at least p, impossible with p−1 factors each having only simple roots.

Lean verifies this coefficient alternative, with the hypotheses on degrees and rational root multiplicities explicit. The translation to and from moments is a written argument.

[Low-degree proportionality](../lean/TetraStereo/Combinatorics/TernaryPencil.lean) · [Product and derivative](../lean/TetraStereo/Combinatorics/TernaryWronskian.lean) · [Central coefficient theorem](../lean/TetraStereo/Combinatorics/TernaryHoles.lean) · [Finite test](check_plane.py) · [Exact replay](check_plane.log)

### Why equal summands cover every point

For p−1 copies of one quadruple, Q^(p−1) already has nonzero central coefficient. Over a splitting field Q is a product of two independent linear forms. The substitution sending X,Y to these forms is invertible on the quotient by (X^p,Y^p), by the characteristic-p power rule in both directions. The top degree of the quotient consists of just the central monomial. Its image cannot vanish. Thus p−1 copies of a single quadruple cover the plane without the final segment.

## Consequences for lattice configurations

Project along a rational two-plane and take all parallel fibers containing four vertices. Each has no three collinear and this persists for all sufficiently large primes. A projected zero sum of length p lifts by the planar sum theorem using the last fiber for the segment. Thus the projected labels are unit. Conversely if the base is unit and each individual fiber is unit then the union is unit by projecting any bad average. This gives **exactly L(d) as the maximum number of four-point parallel planes in dimension d+2**. Attain it using unit squares over a maximum base. A square is unit by applying the binary-coordinate test twice. Hence the maximum in dimension five is **nine**, accounting for 36 vertices when all fibers have size four. Any five-dimensional example of size 42 or more must have at least six vertices outside the full planes in each fixed direction.

The threshold four is necessary. Put Δ = {(0,0),(1,0),(0,1)}. In dimension three use the layers

    (0, Δ),    (1, Δ),    (2, (1,1)+Δ).

The base 0,1,2 is not unit. Each separate triangle is unit. Any bad average spanning layers must have first coordinate 1. It needs both extremes, and the signed integral expression requires the middle layer by parity. With extreme weights t,t and middle weight 1−2t, where 0<t<1/2, the last two coordinates are both positive and sum to at most 1+2t<2. They cannot both be integers. Thus the nine vertices are unit.

There is an additional rigidity phenomenon in dimension four. If four parallel planes are full, their projections form a quadruple with no three collinear. Any further plane containing even two vertices would let us choose one projected label there, and offset it with p−1 choices in the projected quadruple by the equal-summand argument. The planar theorem lifts the choices to a nonconstant zero sum. **All other planes contain at most one vertex.** For four parallel chords in dimension three the same argument uses the one-dimensional choice lemma, so there can be no further vertices at all.

The planar theorem, applications and counterexample are written proofs. No claim of historical priority or of a determination of L(5) is made here.

