# Independent source review of the rational seed theorem

Reviewed on 2026-12-15 against the eight files listed below. I did not write these files. I read the definitions, the reductions and the endpoint proofs and compared the source checksums with their latest bounded build records. All eight checksums matched and all eight logs ended in successful completion. The endpoint log was `LeapRailResults-201653263491593.log`. This is a separate agent's mathematical and source review. I did not rerun the build, independently replay its kernel, or obtain outside expert review.

## Finding

I found no missing hypothesis or counterexample to `Rail.fixed_seed`, `weighted_primitive`, `oriented_primitive` or `square_class_independent` as stated. The claim is valid for the specified rational coordinate frame and the prescribed observer equations. For a nonempty connected chain write n ≥ 1. At n = 0 the pairwise connectivity condition is vacuous, the empty assignment is unique and the two degree formulas give 1.

## Adversarial checks

* In `Fits` the observations really are the embedded chain's normalized squared projections. Each normal must have unit norm and pass all four carrier signs at each of three sites. The diagonal projector readings, seed and adjacent link are additional observer equations. The link is quartic in the decoded scalar. It does not follow from a covalent bond or from the sign tests. A claim that the links themselves are affine in the original six readings would exceed this proof.
* The seed bound keeps all subtractions in the integer recurrence exact. The nominal coordinate magnitudes lie strictly between 0.57 and 0.59. A single negative coordinate makes at least one carrier projection negative, since with two positive coordinates the relevant upper bound is 20(0.59 − 0.57) − 0.57 < 0. Two or three negatives also violate a carrier sign. This is consistent with the branch proof in `signed_unique`. Galois sign changes count distinct algebraic conjugates. They do not count legal geometric solutions.
* The three integer numerators have residues 5, 6, 6 modulo 7. Neither 5 nor 6 is a square there, but 2 is. Therefore some odd prime has odd valuation in each. A private prime cannot divide an earlier or later numerator, since factors pass into subsequent N values and the denominator is a power of two. Within a ring the differences leave potential collisions at 13 or 7, excluded respectively by 13 dividing the initial N and by the nonzero residues. The common denominator factor 3 is excluded because 3 divides every N. The square-class argument survives reduction of the fractions.
* For the projector upper bound the two products using the first coordinate as pivot recover the third product by division by the nonzero rational pivot square. For the matching lower bound the single-ring sign flips isolate the two relative signs even if weights on different rings have opposite signs. The selected row has no zero coefficient and each selected rational weight is nonzero. The coordinate sum counts all independent component signs. The field claims concern the degrees of the generated fields and of explicit primitive elements, as distinct from the degree of each entry.
* The restriction to one selected reading per ring and nonzero rational weights is material. Setting one weight to zero can omit a ring. Allowing arbitrary nonzero coefficients on all six readings admits the rational trace identity 80 ΣU − 9 ΣL = 71 on one unit normal. The weighted conclusion cannot be advertised as applying to all nontrivial linear combinations. The degrees here are attained bounds for this construction. The endpoint alone supplies no universal upper bound for arbitrary polynomial couplings on a connected chain.
* The proof uses the indexed chain and its ordered sites. It does not identify a conformational force law, establish physical realizability, infer descriptor priorities or establish numerical robustness. Arithmetic field degree does not imply a tolerance estimate.

The inspected sources contained no placeholders, custom axioms or native evaluator assertions. The endpoints use `assert_kernel_only`. The referenced existing lemmas I checked include `Chain.observed_eq`, `Chain.connected`, `Conj.eq` and `conjugate_bound`.

## SHA256 of reviewed source files

Paths are relative to the rail checkout.

```
eee34312685d202258a01c56959bb80f8c203c1a95cc89d63fcf236766f94bb6  TetraStereo/Combinatorics/LeapRailConjugates.lean
fb46a5bbfd30468d3388be650cbef08b838b938e3a9896d72893cefc2febd7d7  TetraStereo/Combinatorics/LeapRailGeometry.lean
40b3184f640ca846cd58dcc3a91da496754b61458313f520f910f3bbfdc14467  TetraStereo/Combinatorics/LeapRailIndependent.lean
3b7e204440fd5e3ebb9f7348fe6874ee317dfe30297d9a068f4da80bbce11270  TetraStereo/Combinatorics/LeapRailMarks.lean
b7d692db4d9e4f6bc21a8c8b8ea9b4be7aaf86a64cf7dc80c00c18f95fef2e39  TetraStereo/Combinatorics/LeapRailReadings.lean
f97546f5a160d077f921e3b309bc544fdc0b228985bfa46a5bef0cbe03fa7f01  TetraStereo/Combinatorics/LeapRailResults.lean
dffd19541d3c3e327bc708242912eb5ddfdbf2a348e7b1425cb49a23881b6a65  TetraStereo/Combinatorics/LeapRailSeed.lean
f7abd39abb5edca04292ff2dc4c1868fe1a712263531a0fb8ba72ad41f024c2d  TetraStereo/Combinatorics/LeapRailUpper.lean
```
