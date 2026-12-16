# When repetitions modulo three force extra supports

**Fix two different vertices of the same coordinate parity. If one has a repeated residue modulo three, the pair must share at least two maximal supports. If both have repeated residues, they must share at least three.** Both bounds are attained in small simplices under the assumptions below.

[Lean proof for one or two moving endpoints](lean/TetraStereo/Combinatorics/CongruentContact.lean#L20) · [Residues and five-vertex consequence](lean/TetraStereo/Combinatorics/CongruentResult.lean#L28) · [Replay](REPLAY.md) · [Download](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/endpoint-2026-12-16/congruences/reproduction.zip)

## Hypotheses

Use a five-coordinate integer unit configuration. Record the vertices carrying positive weight in a convex representation of an ordinary lattice point. Keep all inclusion-maximal such sets, called maximal supports. A carrier of a point is a maximal support containing its representing vertices. The carriers are independent of the representation. For points represented using at least two vertices, impose these [two bounds](lean/TetraStereo/Combinatorics/CongruentMoves.lean).

* Each maximal support has at most one point carried by it alone.
* Each pair of distinct maximal supports has at most two points whose carriers are exactly that pair.

The first conclusion uses only the first bound. The result does not assume a vertex count. Applying it to a hypothetical 123-vertex example requires justifying the relevant hypotheses there. The [interval theorem](https://github.com/graviterra/mathematics/tree/65cc659c42247960cddaacf00e26168738a0625e/preprints/zakharov/endpoint-2026-12-16) is independent of this test.

## Why changing one endpoint tells us about the other

Call the vertices x and y. Their midpoint m is integral. Suppose another label, possibly y, has position x + 3d with d a nonzero integer vector. Move x to x + 2d. This keeps its parity and keeps x in the representation with positive weight. More generally the same move works along a segment to x + kd for [any integer k at least three](lean/TetraStereo/Combinatorics/CongruentStep.lean#L17).

The midpoint moves to m + d. Its carriers are a nonempty subset of the carriers of m. If m had just one carrier, that support would have two private points. This proves the first bound.

Now also move y by 2e. The witnesses of the repetitions can be different vertices in different parity classes. Consider the four integral midpoints

> m, m + d, m + e, m + d + e.

Suppose the original pair shares only two supports. Choose a carrier of the last point. It carries all four. If either middle point has only this carrier, the last point also has only this carrier. They are distinct, violating private uniqueness. So both middle points are on both supports. Their representing vertex sets together give the last point’s representing set. All four points therefore have exactly the same two carriers. But [at least three are distinct](lean/TetraStereo/Combinatorics/CongruentSquare.lean), even when the steps coincide or cancel. This contradicts the second bound.

**Five vertices suffice for a further restriction.** Pick five or more vertices in one parity class, each with a repetition somewhere modulo three. If one belonged to only three nonsingleton maximal supports, every other selected vertex would have to lie on all three. Their intersection holds at most four vertices by the flat bound. Thus [every selected vertex has degree at least four](lean/TetraStereo/Combinatorics/CongruentResult.lean#L66).

## Sharp examples

Here e₁ through e₅ are the standard basis vectors. Indices start at 0. In each row test vertices 0 and 1. A digit string lists the indices in a support.

| Repeated endpoints in the tested pair | Vertices in order | Common maximal supports |
|---|---|---|
| [One](evidence/two.csv) | 0, 2e₁, 3e₂, 3e₃, e₂ + 2e₄ | 012, 013 |
| [Both](evidence/three.csv) | 0, 6e₁, e₂, 2e₂ + 6e₃, e₂ + 3e₄, e₂ + 3e₅ | 0123, 0134, 0135 |

The vertices in each example are affinely independent, so they satisfy the unit condition. These examples use the displayed ambient lattice. There is no assumption that the vertices generate that lattice. The examples establish sharpness for the hypotheses here, without an additional normalization assumption.

The two tables are exact finite checks, separate from the Lean proofs. To reproduce them, loop over nonnegative integer weights summing to six. Divide the weighted sum of the displayed vertices by six and retain it if all coordinates are integers. The tables include vertices. There are 18 and 43 lattice points respectively, of which only five and six are vertices.

For completeness, if the coordinates are (a,b,c,d,e), the non-origin barycentric weights multiplied by six are (3a, 2b − d, 2c, 3d) with e = 0 in the first example, and (a, 6b − 2c − 2d − 2e, c, 2d, 2e) in the second. This proves that the enumeration misses no lattice point. Keep the maximal supports, then for each nonvertex count the maximal supports containing its positive entries. Every maximal support has exactly one private point. The maximum number carried by exactly a given pair is two in the first example and zero in the second.

Graviterra · Research with ChatGPT Astra · 16 December 2026
