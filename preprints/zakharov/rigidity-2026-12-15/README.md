# What would a gap of six look like?

**There is only one possible pair of answers, 42 and 48.** A gap of six also forces the four-dimensional maximum to be 21. Lean proves that the larger configuration then has a particular projection at an appropriate prime.

[Main Lean statements](lean/TetraStereo/Combinatorics/ShortLastSix.lean) · [Verification](REPLAY.md) · [Complete archive](https://github.com/graviterra/mathematics/raw/refs/heads/main/preprints/zakharov/rigidity-2026-12-15/reproduction.zip)

For a prime *p*, let *w*(*p*, *d*) be the largest size of a set of vectors over the field with *p* elements in dimension *d* for which every zero sum of length *p* is constant. Repetitions are allowed. Let *L*(*d*) be the corresponding maximum number of vertices of a hollow rational polytope in dimension at most *d*, with the lattice intrinsic to each face.

Our [eleven-size comparison](https://github.com/graviterra/mathematics/tree/fa0330a4c7c9a71ddcfa0242e7da628e70367eea/preprints/zakharov/axes-2026-12-15) proves that the two maxima in dimension five differ by at most six for every prime *p* > 2<sup>1,048,576</sup>. Everything below assumes that cutoff.

## A specific arrangement of 48 labels

Take all quadruples of nonnegative integers summing to three. They form the twenty lattice sites of a tetrahedron. Three entries determine the fourth. Use those three entries as the first part of a point in five dimensions and choose two more coordinates over the prime field. The same two coordinate axes serve all labels. The theorem forces the following populations in a suitable representation.

| Site type up to permutation | Number of sites | Labels at each site | Total |
|---|---:|---:|---:|
| Vertex (3, 0, 0, 0) | 4 | 0 | 0 |
| Edge (2, 1, 0, 0) | 12 | 3 | 36 |
| Face center (1, 1, 1, 0) | 4 | 3 | 12 |

This restriction concerns actual five-dimensional sets. All 48 points must satisfy the zero-sum condition simultaneously.

| If the gap reaches six | What Lean requires |
|---|---|
| [The field maximum is larger](lean/TetraStereo/Combinatorics/ShortLastSix.lean#L40) | *L*(5) = 42 and *w*(*p*, 5) = 48. The displayed projection exists at *p* itself. The prime divides all six nonzero obstruction integers at sizes 43 through 48. |
| [The lattice maximum is larger](lean/TetraStereo/Combinatorics/ShortLastSix.lean#L53) | *L*(5) = 48 and *w*(*p*, 5) = 42. The projection exists at arbitrarily large auxiliary primes. The two additional coordinates may vary with the prime. |

We have proved necessary conditions. The existence of such an arrangement and the possibility of a gap of six remain undecided here. In particular, [the bound improves to five](lean/TetraStereo/Combinatorics/ShortLastSix.lean#L68) if *L*(4) differs from 21 or if *L*(5) is neither 42 nor 48.

## Why these populations are forced

1. **Parity eliminates the 50-point case.** Earlier inequalities left two possibilities for the pair consisting of *L*(4) and the larger five-dimensional maximum. They were (21, 48) and (22, 50). In one layer, three lines and three single sites count each covered label twice. Their nominal combined bound of 39 therefore drops to 38. [The resulting inequality](lean/TetraStereo/Combinatorics/ShortLastParity.lean#L46) is 3*n* ≤ 61 + 4*L*(4) for this tetrahedral chart, excluding (22, 50).
2. **The chart retains the original zero-sum condition.** [Recovering the affine chart coordinates](lean/TetraStereo/Combinatorics/SmallSpatialRank.lean) and [completing them by two directions](lean/TetraStereo/Combinatorics/ShortLastLift.lean#L27) lets us work with all the labels in one space.
3. **A full three-site line has a congruence.** Retain its position coordinate and the two other directions. For nine labels in three dimensions, [one triple controls the sum of every bounded integer affine reading](lean/TetraStereo/Combinatorics/ShortLastNine.lean#L27). The positions −1, 0, 1 sum to a multiple of three, so [the two endpoint populations agree modulo three](lean/TetraStereo/Combinatorics/ShortLastLines.lean#L64).
4. **Only the displayed populations survive.** Apply the congruence to lines with nine labels, the ordinary capacity to shorter lists, and the bound of 21 on each facet. [A finite column calculation](lean/TetraStereo/Combinatorics/SmallTriangleCounts.lean#L35) forces equality in all four columns. [The application to the chart](lean/TetraStereo/Combinatorics/SmallTriangleModel.lean#L107) gives the table.

The remaining geometric question is whether the sixteen triples can coexist in one transverse plane without producing a forbidden zero sum. [Excluding such lifts above the cutoff would prove the bound of five](lean/TetraStereo/Combinatorics/ShortLastSix.lean#L76). That would still leave the exact value of *L*(5) and a fully numerical stabilization threshold in dimension five open.
