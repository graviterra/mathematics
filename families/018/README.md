# 018 · What the number of best matches reveals

**Every distinct pair in a library of 2,048 ring classes has the same best error. Counting the ways to attain it gives 97 different answers.** In this ideal C₇₂H₁₄₄ model, twelve carbons may sit above or below a plane. Reflecting all twelve heights identifies complementary sign patterns. Carbon labels stay fixed.

[Read the study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/gauge/README.md) · [Inspect the Lean statements](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalGaugeResults.lean) · [Download the reproduction archive](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-gauge.zip)

## One choice at each carbon

At each carbon, either keep or exchange its two hydrogen labels everywhere. Compare squared distances for atom pairs at most eight bonds apart. For each assignment take the largest absolute discrepancy, then minimize over the assignments.

Starting with all twelve signs positive, changing one sign gives 512,000,000,000 optimal assignments. Starting with alternating signs, changing that same sign gives 385,271,988,224. The surrounding pattern affects the count even though the minimum is identical.

## How many comparisons identify the pattern?

The finite search asks for the exact number of optimal assignments on each comparison. Choosing the next comparison after seeing an answer saves one query in each experiment.

| Comparison | Fixed in advance | Adaptive |
|---|---:|---:|
| Against a known reference | 5 | 4 |
| Against a prescribed change of the unknown itself | 7 | 6 |

These worst-case minima come from finite computations. Lean checks a separate eleven-query recovery theorem **assuming the transfer formula** for the counts. The derivation of that formula from the ideal geometry and the sharp query searches are outside this Lean theorem.

For ordinary length errors every distinct pair has exactly 4,096 optimal assignments at this radius. Rounding can also break ties. Whether an experiment can supply the ideal count remains open.

**[Which comparisons survive an error margin?](ARITHMETIC.md)** All four query minima still hold for an unknown common margin through 4 Å². New panels identify the ring and the range containing the margin. The study also shows how one optimal count on a larger ring encodes an integer factorization.

[All families](../../CONTENTS.md) · [How we work](../../METHODOLOGY.md)
