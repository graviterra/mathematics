# Forty-seven points cannot fit in the ternary five-cube

**Theorem.** A rational unit configuration in five dimensions admitting five independent ternary readings has at most **46** labels. A reading is an affine function with values −1, 0, 1. Independence concerns its linear part. The [known construction](../lean/TetraStereo/Combinatorics/TernarySeven.lean) gives 42. Sizes 43 through 46 remain unresolved here. The unrestricted problem permits sets with no such coordinate system.

This written proof with an [exact certificate](bound.json) and [checker](bound.py) combines the [four-dimensional census](LAYERS.md) with the [halfspace reduction](FULL.md). Lean has not checked this upper bound.

## Why the positions of the labels matter

A four-flat holds at most twenty labels. At nineteen or twenty it must realize one of a short list of sets. Its occupied sites then constrain each crossing flat. If two points in a three-flat have already been selected, nine can be too generous a bound even when the flat contains a nine-point set. That set must include those two particular points.

For a hypothetical example of size at least 47 use the readings as coordinates. By the [center theorem](README.md) zero is outside the interior of the hull. The set spans five dimensions by the four-dimensional bound. The cone of forms nonnegative on all its sites is nonzero and pointed, so an extreme ray is perpendicular to four independent sites. Signed minors and signed coordinate permutations give [125 primitive normal types](FULL.md). For each normal w it suffices to exclude 47 labels among the sites with w·x ≥ 0.

## The covering inequality

Let F be the sites already required and U the remaining eligible sites, disjoint from F. A cover lists subsets S of F ∪ U with a capacity c(S) and positive integer weight a(S). If the smallest total weight covering any site of U is m > 0, then

    m |X| ≤ m |F| + Σ a(S) (c(S) − |S ∩ F|).

Each selected site outside F is counted at least m times. Each subset has only its residual capacity available. The checker compares the right hand side directly with 47m.

1. Integer elimination on site differences gives the affine dimension and independent coordinate columns. The capacities for dimensions zero through four are 1, 2, 4, 9, 20.
2. For a tighter claim in dimension at most three, extend the projection to three columns if necessary. Test against the 269,269 unit sets in the three-cube. The maximum within each mask is tabulated by propagating maxima from subsets by one bit position at a time. If needed, explicitly test whether any larger valid mask fits and contains all required sites.
3. In dimension four a tighter claim is eighteen or nineteen. Test every larger entry in the [catalogue](orbits.json) under signed permutations. Projection onto pivot columns preserves all affine relations.

## Exhausting the alternatives

The file has one record per normal in the order reconstructed by the checker. Site masks use lexicographic order starting at bit zero. Each record contains a principal cover and optional cases for four-dimensional subsets, including oblique ones.

* In the principal case each specified subset holds at most eighteen labels. Include all images under permutations of coordinates preserving w.
* If some subset holds more, permute back to a listed subset. Its selected sites are exactly one of the catalogue entries after projection. The checker enumerates all fitting entries, lifts them and verifies coverage by the supplied representatives under permutations fixing the subset and w. This case requires those sites and excludes the rest of that subset. It assumes no special bound on any other distinguished subset.
* A split on an undecided site gives two cases. One removes it from U. The other moves it from U into F. The same covering inequality applies at each leaf.

The [replay](bound.log) covers 69 subset cases and 6,273 fitting large layers before reducing by their stabilizers. There are 241 point splits and 2,988 final covers. The largest leaf bound occurs at (1,1,1,1,1) and is

    4,699,914,065 / 100,000,001 < 47.

The numerator falls short by 85,982. Thus at most 46 labels can fit. A linear optimizer helped locate covers. Verification uses the saved integer weights, the exhaustive layer lists and integer arithmetic.
