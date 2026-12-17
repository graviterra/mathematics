# Can one number identify a ring?

**Two research manuscripts · TetraStereo · 16 December 2026**

Join four rods of unit length. Allow the loop to fold in three dimensions, with distinct vertices and disjoint opposite sides. Translations, proper rotations and the eight symmetries of the cycle preserve the shape. Write $M$ and $m$ for the longer and shorter **squared** diagonal lengths. The possible pairs satisfy $0<m\le M$ and $M+m\le 4$.

| Question | Read | Check |
|---|---|---|
| Which single base works for all algebraic shapes? | [One base for every ring · PDF](one-base-for-every-ring.pdf) | [Proof map and literature](one-base-for-every-ring.md) · [LaTeX](one-base-for-every-ring.tex) |
| What information must an optimal noisy reading lose? | [What an optimal reading must forget · PDF](what-an-optimal-reading-must-forget.pdf) | [Proof map and literature](what-an-optimal-reading-must-forget.md) · [LaTeX](what-an-optimal-reading-must-forget.tex) |

## An example you can check by hand

Construct the polynomial from the ordered squared distances and signed tetrahedral volumes, using the determinant convention on page 2. For each base, take its minimum over the eight site relabellings. At $+1$ the reading is $8+2(M+m)$. At $-1$ it is $-2(M-m)$.

| Squared diagonals | At +1 | At −1 |
|---|---:|---:|
| 1 and 1 | 12 | 0 |
| 1.5 and 0.5 | 12 | −2 |

From the two readings $P$ and $N$, recover $(P-8-N)/4$ and $(P-8+N)/4$. Every real shape in this family is identified. If each reading has error at most $\eta$, each squared diagonal estimate has error at most $\eta/2$. [Check the inverse](lean/TetraStereo/Combinatorics/UniversalMolJointRenamePolarPair.lean) · [Check the error bound](lean/TetraStereo/Combinatorics/UniversalMolJointRenamePolarMetric.lean)

## Why the two papers belong together

One base can still suffice when all intrinsic features are algebraic. For this polynomial rule, working on the entire algebraic four-cycle family is equivalent to working at every finite size and for every permutation group. This happens exactly for transcendental bases. Each comparison uses the same indexing, units, feature order and group. [Arithmetic criterion](lean/TetraStereo/Combinatorics/UniversalMolJointRenameThreshold.lean)

The second paper asks how far apart two shapes can be while remaining consistent with the same noisy report. Distance here is the larger change in their sorted squared diagonals. At gain at most one and error ±1.5, the smallest worst-case ambiguity is 3. Every invariant continuous optimizer reads $c+M$ or $c-M$. Insisting that all algebraic shapes remain distinguishable at zero error makes 3 an unattained infimum at that noise level. [All optimizers](lean/TetraStereo/Combinatorics/UniversalMolJointRenameOptimum.lean) · [Attainable bounds](lean/TetraStereo/Combinatorics/UniversalMolJointRenameLaw.lean)

A separate model calculation changes the placement of two isotope marks on a four-sulfur ring while retaining the same distance constraints. With opposite marks, two continuous readings suffice even when they must extend to collision limits. With adjacent marks, three are necessary and sufficient under that requirement. [Read the formal comparison](lean/TetraStereo/Combinatorics/UniversalMolJointRenameGraphFourTransition.lean)

These are geometric models. They establish no energy ranking, experimental resolution, molecular stability or IUPAC naming rule. Both papers describe mathematical precedents. Historical priority and independent peer review remain open.

[Recheck the results](BUILDING.md) · [Download the papers, typesetting sources and Lean files](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/ring-readings/2026-12-16/reproduction.zip) · [Project website](https://www.graviterra.org/discoveries#ring-readings)
