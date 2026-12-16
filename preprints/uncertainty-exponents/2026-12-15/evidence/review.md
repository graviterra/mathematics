# Independent source review of the clipping criterion

Reviewed on 2026-12-15 against the six sources listed below. I reviewed the theorem statements, definitions and proofs independently of the Lean author. The construction was discussed between agents before formalization. Each reviewed source digest matched the corresponding latest successful bounded build log. The endpoint log was `LeapInverseClassification-203059595850491.log`. I did not rerun Lean in the other checkout. This is an agent review, without independent expert review or independent kernel replay.

## Finding

I found no counterexample or missing assumption in `Inverse.Form.classification` or `Inverse.Form.exact_realization` as stated. The theorem classifies realizability of a proposed formula on a finite set of block indices. Formulas use coordinates with repetitions, addition, minimum and maximum and one common positive integer denominator. The existence of a formula already supplies an index. The Lean theorem does not derive such formulas from arbitrary semialgebraic inverse problems, prove that all rational piecewise-linear functions have such syntax, or implement a decision procedure.

## Checks of definitions and proof

* `SharpAt` uses a positive lower witness and a uniform upper bound for all sufficiently small positive times. The witnesses may vary with time. The budgets are the exact powers on both sides. The law is required for each strictly positive direction. The model is common to all such directions.
* The necessity proof only uses a uniformly Lipschitz family of blocks on a metric subset. If the clipped law were larger, one could choose θ strictly between the ratio of the two exponents and 1. The original near-extremal pair at t would then meet the clipped budgets at t^θ. The uniform Lipschitz estimate treats the tightened coordinates. The clipped upper bound would be asymptotically smaller than the original lower witness. There is no assumption of continuous maximizing paths in this direction.
* For a proposed formula monotonicity, continuity and homogeneity extend clipping to nonnegative exponents. If the rate exceeded every coordinate, the resulting constant vector would force unit slope on the diagonal. Monotonicity then contradicts the alleged excess. The maximum bound follows from clipping within this formula class.
* The witness is a compact union of two graphs over a cube, using the product sup metric in ambient dimension 2m+1 and m linear blocks each of dimension m+1. The common base scaling is at least the number of leaves and the denominator, sufficient for the Lipschitz bounds on each graph. The auxiliary coordinates are minima of the height and individual d-th powers. The cross-graph estimate needs the clipping identity and handles zero budgets by a separate continuity argument. The displayed pair at componentwise d-th roots attains the maximum on the entire closed budget cube. At zero budget it gives injectivity. Strictly positive exponent vectors give two continuous maximizers starting together at zero for every positive time through one.
* The construction is visibly piecewise polynomial on the cube. There is no separate formal semialgebraic predicate or dimension theorem in these files. The blocks read the scaled base and one clipped auxiliary coordinate. They do not read the height directly. The restriction to the unit cube and exact scaling are essential to the numerical formula.

## Counterexamples to stronger formulations

* The average (r₁+r₂)/2 is continuous, homogeneous, monotone and below the maximum. At (1,3) it gives 2. Clipping to (2,3) gives 5/2, ruling it out.
* On [0,1] the map x ↦ x^√2 is Lipschitz and injective. Its exact maximum gap for tolerance e is e^(1/√2), by subadditivity of the concave inverse power with equality at zero. This gives an irrational rate outside the proposed syntax. A claim that every Lipschitz model has rational exponents is false.
* The identity from the ordinary interval to the same interval with metric |x−y|^(1/2) has rate 2r, which fails clipping. The Lipschitz assumption cannot simply be removed.
* The block x ↦ 2x on the unit interval has rate r and exact diameter t^r/2. The exact normalization t^α belongs to the constructed witness. It does not follow for every model realizing α.

The six sources contain kernel-only assertions. I found no placeholders, unsafe proof shortcuts, native evaluator assertions or custom axioms in the reviewed files.

## SHA256 of reviewed sources

Paths are relative to the inverse checkout.

```
412399dfa7eb9e0ba803ca62fa3d30e6c0b0dcc3fb47c6efe7cb55722e078e0b  TetraStereo/Combinatorics/LeapInverseClassification.lean
ab5cd68271aeb605a112f996de44913c8a6d0b6065fd8f6e8f6cdaab0118c56c  TetraStereo/Combinatorics/LeapInverseClip.lean
11cd726b9be25b6c691e90648b6e51e35c7044fd17a47e58471f82be88b1c8a7  TetraStereo/Combinatorics/LeapInverseExact.lean
7fd8378896ce2606e69ce7d98eef6d5b9fa734654cace78b47584f3732d9631c  TetraStereo/Combinatorics/LeapInverseFormula.lean
712233fe3ecf91518873bb7f6752599d15f5943a3c57d5e3c5108ad9ce003fce  TetraStereo/Combinatorics/LeapInverseNecessary.lean
b6465a1245432193aed50496907dd14e489faeebce71d45118b57262c2f6b1e7  TetraStereo/Combinatorics/LeapInverseSheets.lean
```
