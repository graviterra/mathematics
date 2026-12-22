# Review record for the 21 December research draft

The checks below were performed by AI agents using separate instructions. They are internal adversarial review. The draft has no claim of external referee approval or of priority.

## Challenges to the proofs

| Review | What was tested | Outcome |
|---|---|---|
| Universal result and lower family | Simultaneous phase choice, first midpoint disagreement, degree reduction, subset incidence rank, cyclotomic card matches and the example at 11 | The reviewer reproduced the fourteen difference inverses, sixteen matched images and both exact counts. The draft now states the common minority layer explicitly and explains that the sum of the two live frequencies is registered. |
| Shorter tests | Phase comparisons at orders eight and ten, paths in the live support, residue lifting and the link to the Lean statements | The reviewer checked the costs and the descent from the phase recurrence. The tests keep their support hypotheses. |
| Ten offsets from a primitive pair | A first proof using two rotated grids was checked. A separate reviewer then challenged the stronger proof in this edition, which needs just one reference word. | The second review checked the first exceptional degrees, the first quadratic contribution, both determinants and the two missing high powers. The final text explains the role of the origin in the zeroth power sum. The revised proof now obtains the frequency implication in Lean using a direct polynomial coefficient calculation. |
| Six offsets with symmetry | Recovery of the cyclic three-deck, including equality at the fourth-power threshold, the phase argument at small prime divisors and the two six-cycles | The reviewer checked the example at 73 and corrected the wording about the orders of the characters. The formalization now includes recovery of the cyclic three-deck and its use in the scanner theorem. |
| Source review | Models, axioms, exact counts, determinant normalization and dependencies of the final statements | The draft distinguishes unit-step containment counts from the all-step parity definition at composite moduli. The earlier hypothesis `PrimeRing.ResidueCover` is now the conclusion of `PrimeRing.residue_cover` under the primitive pair test. |

## Review of the formal extension

A separate agent read all 34 additions, traced both final statements back to their scanner definitions and compared the import closure with the replay lists. The review confirmed the reference-only conditions and the absence of a residual support assumption at ten. It identified stale scope descriptions in the manuscript and build instructions, which have been revised. The mathematical sections now use direct polynomial coefficients and triangular interpolation. This static review is distinct from the independent Lean kernel replay.

Two additional readers challenged the revised mathematical arguments. They checked the exceptional degrees and determinant in the ten-offset proof, equality at the size threshold and the small quotient cases at six. A final source review checked the arithmetic corollary and the 73-site example.

## Review of the released proof archive

Three readers independently checked the ten-offset implication, the symmetric six-offset theorem and example, and the archive. The archive review found that a secondary build guide still selected the 612-module predecessor. The corrected guide and module catalogue point to `FourLawRingProof`, whose import closure contains 646 modules. The 34 additional modules all occur in batch 06.

A further review checked the effect of multiplicative symmetry on the primitive pair test. The length-73 example proves recovery at six despite a zero primitive pair coefficient. It makes no claim about the minimum order for that word. Repeating offsets lets the ten-offset table recover every six-offset reading.

## Corrections to attribution and scope

The background now gives the group-action argument for eighteen and cites the earlier prime translation and cyclic deck results. It also identifies the classical inclusion-matrix theorem used in the distinct-site argument. The lower proof uses vanishing fifth finite differences of degree-four polynomials.

The [replay record](REPLAY.md) concerns formal statements. Neither a passing kernel replay nor a favorable internal review determines whether a mathematical result is new. The six-offset question for all prime rings remains open.
