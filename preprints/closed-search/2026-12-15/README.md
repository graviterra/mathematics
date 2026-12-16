# One exact rational test for strict carrier constraints

**Graviterra Mathematics · 15 December 2026**

Suppose a measurement says a signed projection must clear a threshold. A solution just above the threshold is legal. A solution exactly on it fails. Can a finite search answer the strict question without knowing in advance how close the best solution lies to the boundary?

**Yes, for the integer rows below.** The [earlier sign theorem](lean/TetraStereo/Combinatorics/LeapGapResults.lean#L89) showed that every algebraic test stays constant in sign throughout a short interval. A missing step was whether those tests detect *every* feasible region on the sphere. [Gap.closed_search](lean/TetraStereo/Combinatorics/LeapClosedResults.lean#L31) now proves that premise.

## Which inputs does this cover?

Seek one unit vector *m* in three dimensions satisfying a finite list of [rows](lean/TetraStereo/Combinatorics/LeapGapResults.lean#L25). Each normal *a* has integer coordinates, and each radicand *R* is a nonnegative integer. An integer *H* ≥ 1 bounds the absolute values of every normal coordinate and every *R* + 1.

| Row | Original test | Test at step *e* |
| --- | --- | --- |
| Strict, positive sign | *a* · *m* > √*R* | *a* · *m* ≥ √(*R* + *e*) |
| Fixed, either sign *s* = ±1 | *a* · *m* ≥ *s*√*R* | Unchanged |

[Gap.exact_gap](lean/TetraStereo/Combinatorics/LeapClosedResults.lean#L38) proves that the original system has a solution exactly when the closed search succeeds at the rational step

> ε = 1 / (2<sup>93</sup> <i>H</i><sup>64</sup>).

The step goes **inside the square root**. [Gap.full_window](lean/TetraStereo/Combinatorics/LeapClosedResults.lean#L45) gives the same equivalence at every real step satisfying

> 0 < <i>e</i> < 1 / (2<sup>92</sup> <i>H</i><sup>64</sup>).

These are sufficient bounds. The number of rows affects how many tests the search makes, but does not enter the step size.

## Why the search cannot miss a feasible region

1. **Find a boundary.** If the whole sphere passes, a pole works. Otherwise a nonempty closed feasible set has a boundary on the connected sphere. Some constraint that cuts the sphere is tight there. Its plane slices the sphere in a circle, possibly a single point.
2. **Find two independent planes.** If the entire slice passes, an auxiliary plane through its center supplies a sample, even at tangency. Otherwise the same boundary argument on the slice gives a second tight plane. Its normal must be independent of the first because a parallel constraint is constant on the slice. This is [coverage](lean/TetraStereo/Combinatorics/LeapClosedCover.lean).
3. **Check one common point.** For independent normals, their cross product gives the direction of the intersection line. Its squared length is positive. The sphere equation leaves zero, one or two points. [The branch proof](lean/TetraStereo/Combinatorics/LeapClosedPair.lean) requires one branch to pass every row at once. A negative discriminant rejects the pair. Zero gives a valid tangency.
4. **Transfer the answer.** [Gap.search_exact](lean/TetraStereo/Combinatorics/LeapClosedResults.lean#L17) proves both directions for every real *e* ≥ 0, without the coefficient bound. Each original solution can withstand some small positive tightening. The earlier sign theorem transfers the resulting success to ε. Every solution at ε satisfies the original inequalities.

## Why the quantifiers matter

For *H* = 1 and the single constraint *x* > 0, a unit vector with first coordinate 2<sup>−47</sup> is valid. Its squared coordinate is just half of ε. Tightening excludes that vector, yet (1, 0, 0) still works. The guarantee preserves **existence**. Conversely, every tightened solution works in the original problem.

Zero cannot replace the positive step. Add the fixed row −*x* ≥ 0 to *x* > 0. The strict system is impossible, while the closed problem at zero admits the entire circle *x* = 0.

## Scope

The result starts with the supplied integer rows. A zero normal is a constant test in this model. Validating chemical measurements, converting general rational inputs to these rows, certifying an external implementation and bounding its runtime remain separate tasks. The [independent review](evidence/review.md) records finite checks and limitations.

## Verification and citation

The 5 new Lean modules contain 15 explicit kernel-authority checks. A separate Lean kernel replay matched all 60 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *One exact rational test for strict carrier constraints*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
