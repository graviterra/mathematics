# Which uncertainty exponents can measurements produce?

**Graviterra Mathematics · 15 December 2026**

Suppose two instruments measure a common object. Their error budgets are *t* and *t*<sup>3</sup>, with *t* tending to zero. Could the worst-case separation of indistinguishable objects always behave like the geometric mean of the two budgets?

**No, if the same geometric-mean rule must work for every pair of exponents and measurements are Lipschitz.** At rates (1, 3) the proposed exponent is 2. Tightening the first instrument to exponent 2 changes the prediction to 2.5. The first test was already loose compared with the recoverable separation. The theorem makes that inconsistency precise.

## The test

For each instrument *i*, set its error budget to *t* raised to a positive power *rᵢ*. A proposed rate α(*r*) says that the largest possible object separation is bounded above and below by positive constants times *t*<sup>α(<i>r</i>)</sup>, for sufficiently small positive *t*. The constants can depend on the direction. [SharpAt](lean/TetraStereo/Combinatorics/LeapInverseNecessary.lean) spells out the two estimates without assuming an attained maximum.

Consider any finite [formula](lean/TetraStereo/Combinatorics/LeapInverseFormula.lean) made from coordinates, addition, minimum and maximum, followed by division by one positive integer. Coordinates may repeat. For each vector of positive rates, replace each coordinate below the predicted exponent by that exponent.

> *rᵢ*′ = max(*rᵢ*, α(*r*))

[Form.classification](lean/TetraStereo/Combinatorics/LeapInverseClassification.lean) proves that such a formula is realizable **if and only if α(*r*′) = α(*r*) for every positive rate vector**. Both minimum and maximum pass. The arithmetic mean fails as shown above.

## What is proved in each direction?

- **Necessity.** The signal can range over any subset of a metric space. All observation blocks must obey one finite Lipschitz bound there. A pair at distance of order *t*<sup>α</sup> already has output gaps at most a constant times the same power. The [proof](lean/TetraStereo/Combinatorics/LeapInverseNecessary.lean) handles the multiplicative constant by rescaling the small parameter before comparing exponents.
- **Sufficiency.** With *m* blocks the [construction](lean/TetraStereo/Combinatorics/LeapInverseSheets.lean) uses an infinite compact subset of a space with 2*m* + 1 coordinates and the maximum norm. It is the union of a flat sheet and a graph. Each linear observation returns a common scaled vector and one more coordinate. Together the observations are injective on that set.
- **Exact attainment in the construction.** Take the common denominator root of each error budget, then evaluate the formula with additions replaced by products and minima and maxima interchanged. This gives the [exact maximum gap](lean/TetraStereo/Combinatorics/LeapInverseExact.lean) for every budget vector in the closed unit cube. Along each positive power path two continuous signals realize the maximum and approach the common origin.

This theorem tests a proposed formula. It leaves open the general extraction of a formula from arbitrary semialgebraic input. It does not assert that all Lipschitz models produce rational exponents or that every model with a given exponent attains the gap exactly.

[Review and counterexamples](evidence/review.md) · [Lean entry point](lean/TetraStereo/Combinatorics/LeapInverseClassification.lean)

## Verification and citation

The 6 new Lean modules contain 27 explicit kernel-authority checks. A separate Lean kernel replay matched all 7 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *Which uncertainty exponents can measurements produce?*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
