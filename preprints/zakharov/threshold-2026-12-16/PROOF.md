# Why a missing size is impossible

[Result and recurrence](README.md) · [Lean endpoint](lean/TetraStereo/Combinatorics/ShortExactResult.lean) · [Replay](REPLAY.md)

## 1. Look at the first missing size

The [finite comparison](https://github.com/graviterra/mathematics/tree/4a2aaa8803f7063aa78c6da37a6402b03d7b3b75/preprints/zakharov/transport-2026-12-15/) gives *w*(*p*, 5) ≤ *L*(5) for *p* > T(106). If strict, take *m* = *w*(*p*, 5) + 1. The [descent reduction](https://github.com/graviterra/mathematics/blob/fcc04a7f381408adabe294bf94562ca368fc2631/preprints/zakharov/descent-2026-12-15/lean/TetraStereo/Combinatorics/ShortDescentResult.lean#L62) puts *m* between 43 and 53. It supplies a configuration *X* over a finite extension of the prime field with a successful local test. Beyond small integers, all coordinates together use at most 106 field elements.

Here a reading is an affine function evaluated on the points. We may choose a different function on each mixed list of length *p*. **Local** means that the function takes prime-field values at every label in the list. **Global** requires prime-field values at every label in the array. Either way the sum on the list must be nonzero. The largest possible size under the global condition is *w*(*p*, 5). Constructing a globally successful array of size *m* contradicts its definition.

## 2. Keep all restrictions on the same labels

A separate realization of each small piece could lose the incidences needed to count their intersections. Instead [transfer all bounded rows](lean/TetraStereo/Combinatorics/ShortExactCapsTransfer.lean) to a single configuration at an auxiliary prime *q*. The possible pairs of labels and bounded integer values form a finite set. Taking the subsets of this set that occur as affine readings retains the restrictions together. The transferred array is hollow at *q*.

The [common terminal test](lean/TetraStereo/Combinatorics/ShortExactCapsRoot.lean) uses the same integer rows in both characteristics. Count independent rows modulo constants. Four would already allow direct descent. A constant or a line cannot hold enough labels. Rank two gives a doubled triangle. In rank three there is either a projection back to this case or a [finite spatial classification](lean/TetraStereo/Combinatorics/ShortExactCapsModels.lean). The weighted covers and line congruences leave a pyramid and a simplex of side three.

## 3. The doubled triangle

The three nonnegative barycentric coordinates have sum two. If a list of length *p* sums to zero in these coordinates modulo *p*, their integer sums are multiples of *p* adding to 2*p*. At least one vanishes. Consequently the entire list [lies on a single side](lean/TetraStereo/Combinatorics/ShortExactTriangle.lean).

Call a side strong if two independent linear forms on the three remaining coordinates give prime-field sums for every list on that side whose two fixed coordinate sums vanish. If all sides are strong, a [common projection](lean/TetraStereo/Combinatorics/ShortExactTrioDescent.lean) succeeds. Otherwise the [population constraints](lean/TetraStereo/Combinatorics/ShortExactPlaneSize.lean) force *m* = 43 and *L*(4) = 21. A weak side has 17 or 18 labels. Keep its coordinate with values 0, 1, 2 when [extending the terminal test](lean/TetraStereo/Combinatorics/ShortExactPinned.lean). A hollow line cannot carry those three values. On a wide doubled triangle, the [middle level](lean/TetraStereo/Combinatorics/ShortExactWide.lean) occupies at most two sites, and one extreme occupies a single site. Each site holds at most four labels. At most eight in the middle forces five at each extreme by the population constraints. Five labels cannot fit on the single site.

The remaining plane gives a [binary coordinate](lean/TetraStereo/Combinatorics/ShortExactGetBinary.lean). Its two levels each have nine labels, and the other two sides have 21 each. A [simultaneous projection](lean/TetraStereo/Combinatorics/ShortExactLayerBound.lean) handles both levels and the other sides. This [closes the triangle](lean/TetraStereo/Combinatorics/ShortExactBinaryFinish.lean).

## 4. The spatial cases

An excess of labels [forces four distinct maximal groups](lean/TetraStereo/Combinatorics/ShortExactGroupsResult.lean) carrying incompatible directions. A forced direction restricts the rank available on a containing face. A [four-dimensional bound](lean/TetraStereo/Combinatorics/ShortExactFour.lean) allows at most twenty labels for a rank-three terminal test. The proof uses congruences on nine-label sections to exclude the last 21-label possibility.

- In the [pyramid](lean/TetraStereo/Combinatorics/ShortExactCapsModelsPyramid.lean), the four groups force the base to carry such a test on 21 labels. This contradicts twenty.
- In the simplex, the [pair restrictions](lean/TetraStereo/Combinatorics/ShortExactCapsModelsPair.lean) and [common-centre argument](lean/TetraStereo/Combinatorics/ShortExactCapsModelsCentre.lean) allow an [injective assignment to facets](lean/TetraStereo/Combinatorics/ShortExactCapsModelsForced.lean). Four groups and four facets force a direction on every facet. On each facet of size at least 19, the [rank-three test retains the parent coordinates](lean/TetraStereo/Combinatorics/ShortExactCapsModelsRows.lean). The [resulting lift](lean/TetraStereo/Combinatorics/ShortExactCapsModelsLift.lean) therefore projects to the original labelled facet. The [verified facet tables](lean/TetraStereo/Combinatorics/ShortExactSimplexShadow.lean) now bound the entire array by 42.

The proof uses the certified tables already in the Lean dependency tree. Neither an external search nor an assumed table of answers is an input to the final theorem.

## 5. From the geometry to the cutoff

[The final module](lean/TetraStereo/Combinatorics/ShortExactResult.lean) combines the three exclusions in `joint_bound`. Separately, `entry_bound` rules out 127 labels by restricting to them and reserving one parameter step for larger integer rows. Thus every locally successful input with a positive parameter budget *r* at *p* > T(*r*) has at most 126 labels. The geometry supplies a globally successful replacement in the same field.

At *r* = 106 this contradicts the first missing size. For completely unrestricted coordinates and *p* > T(630), translating one of 127 labels to zero leaves 126 × 5 = 630 entries to transfer. This first bounds the size by 126. The resulting array then has at most 630 entries, so the same replacement theorem applies.
