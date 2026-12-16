# At most one support can have two private lattice points

**In a normalized five-dimensional unit configuration with 124 vertices, every maximal support containing at least two vertices has exactly one private lattice point, with at most one exception.** The exception, if present, has exactly two. No point can have exactly that exceptional support and one other as its carriers.

[Lean theorem](lean/TetraStereo/Combinatorics/CubicResult.lean#L40) · [Verification](REPLAY.md) · [Download the sources and evidence](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/interior-2026-12-16/reproduction.zip)

The [proved bounds](https://github.com/graviterra/mathematics/tree/97c2d93739ed0e2c7dc31017b34175dd1c74ee56/preprints/zakharov/two-2026-12-16) remain **42 ≤ L(5) ≤ 124**. These are necessary conditions on a possible example at the upper endpoint. Existence at 124 and the exact value remain open.

## What is being counted?

Work with integer coordinates in dimension five. The unit condition forbids the average of any list using at least two distinct labels from equalling an integer affine combination of those labels. The normalized hull condition excludes an integral average with positive real weights on all vertices.

A support is a set of vertices on which some strictly positive weights sum to one and give a lattice point. Take the maximal such sets under inclusion. For any lattice point represented using at least two vertices, call the maximal supports containing its representing vertices its **carriers**. [Changing the representation](lean/TetraStereo/Combinatorics/PairSites.lean#L25) preserves the carriers. A private point has exactly one carrier. We count points, including those represented on a proper subset of a carrier.

The [earlier cap](https://github.com/graviterra/mathematics/tree/3fac8c4c3d3906b5c8e674b260fdba06ef0e03e9/preprints/zakharov/three-2026-12-16) allows at most two private points on each support separately. The restriction here is global. With *m* nonsingleton maximal supports, there can be at most *m* + 1 private points in total.

## Why two exceptions are impossible

1. **Keep the same polynomial coordinates for every support.** Record the 126 monomials of degree at most four at each point. Modulo the span of the 124 vertex columns, two dimensions remain. A [single linear section](lean/TetraStereo/Combinatorics/LiftSectionRational.lean#L63) lifts every private class back to its column plus a correction on its own carrier. One map works for all carriers simultaneously.
2. **Two private points on the same support use both dimensions.** Their classes are independent and [span the quotient](lean/TetraStereo/Combinatorics/CubicDouble.lean#L16). If two carriers each had two private points, the class of a point on any third carrier would belong to both spans. A [third nonsingleton carrier](lean/TetraStereo/Combinatorics/CubicThird.lean#L17) exists since two carriers can cover at most 72 vertices and there are at most 32 maximal supports in all.
3. **Test that third point.** Choose an affine form for each carrier, zero on it and strictly positive on the other two chosen points. Their evaluation matrix has zero diagonal and positive off-diagonal entries, hence positive determinant. All three independent forms annihilate the same lifted column by contraction, which replaces a quartic column at a point by the cubic column multiplied by the form's value there.
4. **Separate terms.** With three independent annihilators, [each term must vanish individually](lean/TetraStereo/Combinatorics/CubicIndividual.lean#L13). In particular all three forms vanish at the third point, contradicting strict positivity. This proves the more general [exclusion of membership in two other spans](lean/TetraStereo/Combinatorics/CubicTags.lean#L53) and hence [uniqueness of the exception](lean/TetraStereo/Combinatorics/CubicDouble.lean#L36).

## Why the cubic test works, even on the boundary

The key [four-dimensional lemma](lean/TetraStereo/Combinatorics/InteriorResult.lean#L21) concerns a unit configuration whose original cubic columns are linearly dependent over the rationals. **The cubic column of any fresh integral point in its convex hull lies outside their span.** Zero convex weights are allowed.

Suppose a nonzero dependence and a representation of the fresh point coexist. After clearing denominators, divide the representation coefficients by the corresponding dependence coefficients to obtain distinct ratios. Reducing at sufficiently large primes gives two consequences. Any five original vertices are affinely independent. A nonzero dependence through degree three [requires at least 14 vertices](lean/TetraStereo/Combinatorics/RatioFourteen.lean#L75), by removing four vertices at each degree with an affine factor.

Over the reals, multiplying a centered affine reading by these ratios [gives an affine reading](lean/TetraStereo/Combinatorics/InteriorAction.lean#L44). Choose five vertices enclosing the point, padding its convex representation with zero weights if necessary. Write their weights as *aᵢ* and their ratios as *tᵢ*. The [coordinates of another vertex](lean/TetraStereo/Combinatorics/InteriorCoordinates.lean#L54) in this frame have the form *cⱼ aᵢ / (tᵢ − tⱼ)* with *cⱼ* nonzero.

The other ratios must lie in the four gaps between the five frame ratios. Outside those gaps the coordinates would be nonnegative, placing an extreme vertex in the hull of the frame. Within one gap two vertices cannot have the same sign of *cⱼ*. Order them so that subtracting a positive multiple of one coordinate vector from the other gives a nonnegative remainder. That would express one vertex as a convex combination of the other and the frame. There are therefore [at most 5 + 2 × 4 = 13 vertices](lean/TetraStereo/Combinatorics/InteriorCount.lean#L10), a contradiction.

After projecting a carrier to four coordinates, this gives [at most one independent cubic relation](lean/TetraStereo/Combinatorics/CubicLine.lean#L50) with the point adjoined. The original vertices with nonzero coefficients in any nonzero such relation [span affine dimension four](lean/TetraStereo/Combinatorics/CubicSpan.lean#L48). If a contraction produced a nonzero relation, three annihilators would allow a nonzero form that ignores the omitted coordinate and kills a chosen nonzero coefficient. The resulting relation must be zero, so that form vanishes on the spanning vertices. This proves the termwise conclusion used in step 4.

## Consequences for shared points and parity

- For two distinct maximal supports, if a point has **exactly those two carriers**, it is [unique for that pair](lean/TetraStereo/Combinatorics/PairBound.lean#L72) and each support has exactly one private point. Points with three or more carriers are outside this assertion.
- A unique private point uses a parity class containing no vertex. A matching vertex would give another private point at the midpoint. [Different supports use different classes](lean/TetraStereo/Combinatorics/PairReserve.lean#L23).
- If the exception has no private point in a vertex-free parity class, its two points [trisect the segment](lean/TetraStereo/Combinatorics/PairReserveSlots.lean#L34) joining the two matching vertices. Each of their parity classes contains just one vertex.

The proof builds on the marked-point method of [Wu and Peng](https://doi.org/10.5281/zenodo.25068162). Historical priority and external mathematical review remain open.

Graviterra · Research with ChatGPT Astra · 16 December 2026
