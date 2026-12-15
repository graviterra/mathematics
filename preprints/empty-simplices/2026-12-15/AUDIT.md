# Review record

**Status on 15 December 2026** · Draft for mathematical review. Two AI agents contributed Lean proofs and challenged the draft and one another’s work. Codex integrated the proofs, investigated the coefficient and checked the release. These are internal checks. External peer review, human authorship review and any claim of priority remain open.

## What the review challenged

1. **From a simplex to a bounded rank.** Can restricting to a prime subgroup change the rank question? Does the code count the actual points of a dilation? We checked the edge quotient, the distinction between containing a subgroup and realizing a whole quotient, the case of negative slack, the zero-slack boundary and the endpoint k = n/2. The proof uses a factor of four in the binary construction. The text distinguishes the fixed-dimension prime question of Abend and Schymura from the threshold problem with prescribed dilations.
2. **Equality and exceptions.** A classification by directions could miss a scale or an exceptional prime. We challenged the small-prime reductions at 5, 7 and 11, the energy estimates, the two-factor construction including L = 1 and the scope of the higher-rank projection. The proof specifies nonzero scales. Its description of matrix forms leaves orbit equivalence open. The integer-coordinate examples reproduce the two sixth-dilation counts independently of the Lean classification.
3. **The limit and finite computations.** We rechecked the improved sufficient range n ≥ 9s² in the projection proof, the signs of the marker shifts, the strict inequality for each finite block and the distinction between a fixed prime and a supremum over primes. The review separated the ternary literature bound from our optimization on one family of masks. The latter has an exact comparison over all 262,144 profiles. A final replay correction made the mixed-group test use the coefficients of Section 6.2 and made shell file selection independent of the caller’s directory.

## Evidence by claim

| Claim | What the package verifies | What still uses a written proof or outside source |
|---|---|---|
| Quotients and dilation counts | [Edge quotient](lean/TetraStereo/Combinatorics/EmptySimplexLattice.lean), [point count](lean/TetraStereo/Combinatorics/EmptySimplexLowerCount.lean) in homogeneous coordinates | Change of coordinates from arbitrary affine vertices, Section 3 |
| Theorem 1 | Logarithmic bounds, positive limiting coefficient and its [infimum formula](lean/TetraStereo/Combinatorics/EmptySimplexLimit.lean), [uniform integer bounds](lean/TetraStereo/Combinatorics/EmptySimplexDilations.lean) | Elementary conversion to order k log(n/k) |
| Theorems 2 and 3 | [Exact maximum in the specified range](lean/TetraStereo/Combinatorics/EmptySimplexCyclicity.lean), rank-two necessity and sufficiency, both two-factor criteria, [higher-rank constructions](lean/TetraStereo/Combinatorics/EmptySimplexArc.lean) | Higher-rank necessity via projection and the Ball–De Beule arc theorem |
| Prime five | [Both alternatives and the all-dilations test](lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean) for every qualifying subgroup, plus [coordinate replay](verification/dilations.log) | General polynomial calculation beyond this case and the interpretation of the supplied affine coordinates |
| Section 9 | Conditional [averaging](lean/TetraStereo/Combinatorics/EmptySimplexCapArithmetic.lean) and [702-dimensional arithmetic](lean/TetraStereo/Combinatorics/EmptySimplexResults.lean) in Lean. [Exact replay](verification/capacity-full.log) checks the external triple, 1,768 rows, 1,562,028 row pairs with third-row exclusions and all length profiles | Marker construction and fixed-prime analysis are written proofs. The upper endpoint uses Qian’s external result. The separate Donahue estimate is conditional. We did not rerun either of those external proof packages. |

## Common ways to overstate the results

- Order 25 alone also permits a cyclic group. The two counting functions require the rank-two group and clearance through five.
- The sixth count detects the entire counting function under these hypotheses. It need not identify a simplex up to affine lattice equivalence.
- The optimal choice of lengths 4 and 5 refers to one collection of masks. Stronger absolute ternary bounds are known.
- The limit formula is exact. The numerical interval has positive width. No formal proof here selects a maximizing prime.

[Manuscript](manuscript.pdf) · [Selected Lean assertions](lean/TetraStereo/Combinatorics/EmptySimplexResults.lean) · [Replay](REPLAY.md)
