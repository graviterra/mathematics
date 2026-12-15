# 002 · Simultaneous closure of molecular rings

**Can every ring close on its own while the whole structure fails to close?** Imagine three bridges joining the same two caps. Each bridge can rise or fall at two steps. Take lengths in one common unit.

| Bridge | Step sizes | Possible absolute height differences between the caps |
|---|---|---|
| A | 1 and 1 | 0 or 2 |
| B | 2 and 2 | 0 or 4 |
| C | 1 and 3 | 2 or 4 |

Choose any two bridges. They agree on exactly one height difference. Add the third and there is no common answer.

## Which networks admit this failure?

Give every edge of a finite simple graph a prescribed absolute difference between the real heights of its endpoints. On each simple cycle, test whether the differences can be signed to sum to zero. Each test may choose signs independently.

[Theorem 4 in the research note](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/overlap-note.pdf) classifies the graphs on which passing all these tests guarantees one height assignment **for every labelling** from the integers 0 through m.

| Largest permitted difference | Graphs with the guarantee |
|---|---|
| 1 | All graphs |
| 2 | Exactly the graphs with no K₄ minor |
| 3 or more | Exactly the cyclically orientable graphs |

A graph is cyclically orientable if its edges can be directed so that each cycle without chords runs in one direction. [Speyer’s decomposition theorem](https://arxiv.org/pdf/math/0511233#page=1) explains how these pieces fit. Translate a piece to align a shared vertex and reflect if necessary to align a shared edge. The [literature comparison](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/O.md#o05) examines why the permitted differences matter to the converse.

## A projection with a forced letter

In a synthetic projection of C₆₈H₁₀₂, each of the two benzene rings acts as one cap. All six carbons of a cap share a single depth. With all eight alkene sites set to E, the three pairs of bridges respectively require cap separations in depth of 0.00, 5.12 and 5.20 Å. **Every complete solution has Z at site eight.** The [numerical replay](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/check_ring_overlap.py) gives 1,440 assignments of the 16 individual shoulder signs after fixing a reference height, representing 16 distinct words. Separate cycle tests admit one extra word, all E.

The classification is a written proof. The [coordinate package](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-overlap.zip) tests the fixed projection. The [Lean word theorem](../../formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L64) checks the pairwise and joint outcomes for all 256 words starting from the signed-step rule. The reduction from coordinates to those steps and the general classification are separate written arguments. See [the threshold for independent errors](../../preprints/geometry/#a-measured-replay-of-the-three-bridges). Energy and steric restrictions could change the feasible words.

**Next test.** Perturb projected atom positions while preserving the bond lengths. Can changing each in-plane position by at most 0.001 Å admit all E? The [step error calculation](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/reviews/O.md#o01) allows independent changes to step sizes with flat bonds held fixed.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
