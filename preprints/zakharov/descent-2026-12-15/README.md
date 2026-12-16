# When do local readings give a global configuration?

**Four independent prime-valued affine readings let us move a five-dimensional configuration into the prime field while keeping those four readings exactly.** With three independent readings, any failure forces four different groups of labels. Each group determines a direction in the last two coordinates. The four directions have a cross-ratio outside the prime field.

[Proof guide](PROOF.md) · [Lean result](lean/TetraStereo/Combinatorics/ShortDescentResult.lean) · [Replay](REPLAY.md) · [Source and verification records](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/descent-2026-12-15/reproduction.zip)

## The question

Let *K* be a finite extension of the field *F* of prime order *p*. Choose *m* labelled points in *K*⁵. On each mixed list of *p* labels, find an affine function whose values lie in *F* and sum to a nonzero element. Lists may repeat labels. A mixed list contains at least two distinct labels.

The **local** rule requires prime-field values on the list. The **global** rule requires them on every point. The function may change with the list. The [previous study](https://github.com/graviterra/mathematics/tree/4a2aaa8803f7063aa78c6da37a6402b03d7b3b75/preprints/zakharov/transport-2026-12-15/) shows why a locally successful configuration may fail globally, even on four points.

Can we move the points, keeping all their labels, so that the global test succeeds? A prime-field arrangement with no mixed zero sum suffices. Every nonzero vector sum has a nonzero coordinate.

## How much of the configuration can we keep?

Count independent affine readings modulo constants. A reading here is a row of values, so changing coefficients without changing values adds no dimension.

| Starting data for a locally successful array | Lean conclusion |
|---|---|
| Four independent readings in *F*, *p* > 2ᵐ | [Keep all four](lean/TetraStereo/Combinatorics/ShortDescentFrame.lean#L38) and project the remaining coordinate by one *F*-linear function. |
| Three fixed readings, *p* > 3 · 2ᵐ | [Keep all three](lean/TetraStereo/Combinatorics/ShortDescentDirect.lean#L63) if the forced directions have prime-field cross-ratios. One change of basis and one linear function work simultaneously on the last two coordinates. |
| No global arrangement with those three fixed readings | Under the same size bound there are [four incomparable maximal supports](lean/TetraStereo/Combinatorics/ShortDescentObstruction.lean#L34) with a nonprime cross-ratio. Each has [three independent sums](lean/TetraStereo/Combinatorics/ShortDescentHeavy.lean#L87). The sums on a pairwise intersection have at most two generators. |

Any three directions can be normalized. Four are the first possible obstruction to the common choice of coordinates. A nonprime cross-ratio alone does **not** prove that every possible replacement fails.

## What this says about the maximum

Write *w*(*p*, 5) for the prime-field maximum and *L*(5) for the intrinsic lattice maximum. For *p* above [T(106)](https://github.com/graviterra/mathematics/tree/4a2aaa8803f7063aa78c6da37a6402b03d7b3b75/preprints/zakharov/transport-2026-12-15/#the-numbers), [the exact test](lean/TetraStereo/Combinatorics/ShortDescentResult.lean#L62) reduces a discrepancy to a local array on the first missing size, *m* = *w*(*p*, 5) + 1, between 43 and 53. It must have fewer than four independent global readings. **Every choice of three** admits a chart with the four-direction obstruction. If there are fewer than three readings, that last condition is vacuous.

The [final Lean implication](lean/TetraStereo/Combinatorics/ShortDescentResult.lean#L77) requires a geometric exclusion of these candidates. This edition verifies the descent criteria and several counting lemmas. The exact value of *L*(5) and a kernel-verified two-sided numerical prime cutoff remain open here.
