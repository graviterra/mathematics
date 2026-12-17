# One base for every ring

**A four-cycle tests an arithmetic condition for shape recognition.** TetraStereo research note, December 2026. [Seven-page manuscript source](one-base-for-every-ring.tex).

Take a placement in three dimensions. List all ordered squared distances, then all ordered signed tetrahedral determinants. Treat these numbers as coefficients of a polynomial in one variable. Evaluate it at a fixed real base under every permitted permutation of the sites. Keep the smallest reading.

**Exactly the transcendental bases distinguish all algebraic shapes.** Testing this property on the algebraically replayable configurations of a single unit four-cycle, allowing its eight relabellings, is equivalent to testing every finite size and permutation group. This is a test on an entire infinite family. Each comparison fixes the index set, order of features, length unit and permutation group. A match requires one permutation, a translation and a proper rotation.

## Why four sites suffice

The sorted squared diagonals of the unit four-cycle fill the region $0<b\le a$ and $a+b\le4$. They classify these shapes up to the allowed moves. At base 1 the reading reduces to $2(4+a+b)$, so $(1,1)$ and $(3/2,1/2)$ both give 12.

For **any continuous scalar**, choose three corners of a triangle in that region. The median of their readings occurs again on the opposite edge. The corners can be chosen so that the two shapes differ in a sorted squared diagonal by more than any prescribed number below 2.

For an algebraic base, equality of readings has a rational polynomial definition. Real closed field transfer preserves the **joint statement** that two valid configurations have equal readings and remain far apart. Both placements can therefore be chosen with algebraic coordinates. For a transcendental base, equality between two minimizing polynomials with algebraic coefficients forces all their coefficients to agree. That gives a proper match.

The algebraicity condition concerns the intrinsic features. Translating the entire placement by an arbitrary real vector leaves them unchanged. An exact replay uses a real root of a rational polynomial together with decoding expressions.

## Two exact measurements for all real shapes of the unit four-cycle

Use the *same polynomial* at $+1$ and $-1$. Reversing the first two indices of each determinant reverses its sign and preserves its weight. In the distance block $-1$ weights each entry by the parity of its last index. The sides cancel, leaving twice the difference of the squared diagonals. A quarter turn reverses that difference, so the minimum selects its negative magnitude.

$
S_+=8+2(a+b),\qquad S_-=-2(a-b).
$

Thus the second reading separates the two shapes above, giving $0$ and $-2$. Recover the sorted squared diagonals as $(S_+-8-S_-)/4$ and $(S_+-8+S_-)/4$. In fact

$
4\max(|\Delta a|,|\Delta b|)=|\Delta S_+|+|\Delta S_-|.
$

With error at most $\eta$ per report, the two estimates err by at most $\eta/2$ each. The formulas hold even at collision limits. The impossibility for a single reading already holds on the strict real shapes. For what one calibrated reading can preserve, see [What an optimal reading must forget](what-an-optimal-reading-must-forget.md).

## What can be computed

- For unrestricted real shapes, no single base works. On the algebraic family even a positive tolerance can confuse distant shapes. A panel of distinct bases, including consecutive positive integers, gives a different guarantee. For $d=n^2+n^4$ features, group $G$, $s$ known erasures and $e$ arbitrary replacements, more than $|G|^2\max(d-1,0)+s+2e$ readings suffice for uniqueness. The proof also bounds feature error under one common relabelling. The bound need not be efficient or well conditioned.
- An executable counter takes supported OpenSMILES text and a geometry plan. It uses an input-dependent rational computation. In finite cases it selects the least **valid** code in each orbit. Dividing a finite labelled count by the group order works precisely when all moves preserve validity and all stabilizers of labelled shapes up to proper motion are trivial.

| Idealized input and plan | Labelled classes | With graph symmetry |
|---|---:|---:|
| `C1CC1` with unit bonds and fixed C–C–H bends | 8 | 1 |
| `P12P3P1P23` with six unit edges | 2 | 1 |
| `S1SSS1` with four unit edges and disjoint nonadjacent edges | Infinite | Infinite |

These are theorem-level results for specified models. Neither chemical stability nor IUPAC assignments follow from the counts.

## Lean proof guide

| Claim | Source |
|---|---|
| Proper motion and algebraic replay | [Feature completeness](lean/TetraStereo/Combinatorics/UniversalMolJointPose.lean), [replays_iff](lean/TetraStereo/Combinatorics/UniversalMolJointRoot.lean) |
| Arithmetic threshold and rational definability | [four_universal and universal_iff](lean/TetraStereo/Combinatorics/UniversalMolJointRenameThreshold.lean), [exact_algebraic](lean/TetraStereo/Combinatorics/UniversalMolJointRenameSignal.lean), [definable](lean/TetraStereo/Combinatorics/UniversalMolJointRenameDefinable.lean) |
| Forced collisions | [Median argument](lean/TetraStereo/Combinatorics/UniversalMolJointSquareFoldWidth.lean), [joint transfer](lean/TetraStereo/Combinatorics/UniversalMolJointRenameCollisionTransfer.lean), [near_two](lean/TetraStereo/Combinatorics/UniversalMolJointRenameCollisionWidth.lean), [positive tolerance](lean/TetraStereo/Combinatorics/UniversalMolJointSquareFoldReplayNoise.lean) |
| Two evaluations | [Cancellation](lean/TetraStereo/Combinatorics/UniversalMolJointRenamePolar.lean), [decoder and sharp minimum](lean/TetraStereo/Combinatorics/UniversalMolJointRenamePolarPair.lean), [isometry and error](lean/TetraStereo/Combinatorics/UniversalMolJointRenamePolarMetric.lean) |
| Real panels | [Collision bound](lean/TetraStereo/Combinatorics/UniversalMolJointRenameSamples.lean), [integer panel](lean/TetraStereo/Combinatorics/UniversalMolJointRenameSamplesPanel.lean), [noisy_correction](lean/TetraStereo/Combinatorics/UniversalMolJointRenameSamplesRobust.lean) |
| Finite census | [Scalar construction](lean/TetraStereo/Combinatorics/UniversalMolJointSheetsFold.lean), [valid representatives](lean/TetraStereo/Combinatorics/UniversalMolJointRenameFilter.lean), [census_exact](lean/TetraStereo/Combinatorics/UniversalMolJointRenameCount.lean), [division_iff](lean/TetraStereo/Combinatorics/UniversalMolJointRenameExamplesSharp.lean) |
| Input interpretation and examples | [Graph colors](lean/TetraStereo/Combinatorics/UniversalMolJointRenameGraphSource.lean), [output contract](lean/TetraStereo/Combinatorics/UniversalMolJointRenameSpec.lean), [step bound](lean/TetraStereo/Combinatorics/UniversalMolJointRenameSource.lean), [triangle](lean/TetraStereo/Combinatorics/UniversalMolJointRenameCyclo.lean), [tetrahedron and four-cycle](lean/TetraStereo/Combinatorics/UniversalMolJointRenameTetra.lean) |

## Historical context

[Amir, Gortler, Avni, Ravina and Dym, Appendix B.1, p. 24](https://papers.nips.cc/paper_files/paper/2023/file/84b686f7cc7b7751e9aaac0da74f755a-Paper-Conference.pdf#page=24) encode multisets by summing powers of a transcendental number. This closely anticipates the sufficiency argument. [Dym and Gortler, Proposition 2.5](https://arxiv.org/pdf/2205.02956) discuss invariant embeddings under proper rotations. [Basu’s survey](https://arxiv.org/pdf/1409.1534) gives the quantifier elimination and transfer background for the converse.

[Cahill, Iverson, Mixon and Packer](https://doi.org/10.1007/s10208-024-09656-9) use the same pigeonhole step over pairs of maximizing moves in the [proof of Lemma 20](https://arxiv.org/pdf/2205.14039#page=12). Together with the [Vandermonde construction of full spark frames](https://arxiv.org/pdf/1110.3548) this explains the panel bound. [Mixon and Qaddura](https://arxiv.org/pdf/2212.11156) develop broader stability results. [Bell and Zhang’s DockRMSD](https://doi.org/10.1186/s13321-019-0362-7) supplies molecular precedent for graph-based correspondence.

[Rouillier’s 1999 rational univariate representation](https://doi.org/10.1007/s002000050114) is a precedent for using a separating scalar for a finite solution set. Here finiteness is only required of the projected feature set.

The particular question here is which bases work for this fixed rule, and why the four-cycle alone detects the answer. No claim of historical priority is made.
