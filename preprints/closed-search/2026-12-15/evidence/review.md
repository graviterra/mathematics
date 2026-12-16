# Independent source review of the closed search

**15 December 2026.** I found no missing hypothesis or counterexample in the five modules below. I reviewed them as a separate agent, compared the definitions with the earlier strict-comparisons package, and matched all five source hashes to successful bounded build records. I did not rerun Lean or the kernel replay. External expert review remains open.

## What the proof establishes

`search_exact` proves both directions for every finite list of integer planes and every real step e ≥ 0. The coordinate conversion preserves the unit sphere and every signed inequality. A row that cuts a feasible section must have an independent normal. If the entire section passes, the auxiliary plane samples it even at tangency. The pair test requires D > 0, a nonnegative nested radicand and one common branch for all rows. The poles cover the empty list.

`closed_search` supplies the original `ClosedSearch` premise. Under `RowsBounded`, which requires a positive sign on each moving row, `exact_gap` gives the equivalence at ε = 1/(2⁹³ H⁶⁴). `full_window` extends it to every 0 < e < 1/(2⁹² H⁶⁴). Every tightened witness solves the original system. The converse concerns existence only. For the single row x > 0 at H = 1, a unit vector with x = 2⁻⁴⁷ fails at ε because x² = 2⁻⁹⁴.

## Independent finite checks

I compared the Python intersection formulas with exact Gram matrix calculations on 52,488 ordered pairs, including 7,560 dependent pairs and 3,168 tangencies. All 108,960 row comparisons agreed for both weak and strict signs. On 4,495 axis-aligned or constant systems, I also checked original feasibility by tracking open and closed interval endpoints in coordinates yᵢ = xᵢ |xᵢ|, where the sphere equation becomes Σ|yᵢ| = 1. Every answer agreed with the search at ε.

These checks do not certify the Python implementation, rational input scaling, reading validation or runtime. A zero normal can represent a constant inequality here, while a zero axis or carrier invalidates a reading.

## Reviewed SHA-256 values

```
e55b9ba76c2a7b987c95ac8656572a12a4696e68b066d05218b202993439ff20  LeapClosedBase.lean
8fc82ddd4ce8954d8597c579048aa683ee449d86736607fcd02faaa1dd339b7b  LeapClosedCoordinates.lean
5f3a5fd6ea4e3f0bbdddf0f1df145c673d9f10926564a54087ea81920675a4b5  LeapClosedCover.lean
0f4c7e64c69dba42e2d0ff4981af3f0bb2f4336f02e27c2ef5a6c63106a90982  LeapClosedPair.lean
587d3fe549095e5b09e8a92b2231ba7af25ae9dfee8a63e0900641320dcf5ccd  LeapClosedResults.lean
```
