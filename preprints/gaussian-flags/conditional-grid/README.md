# Where the arithmetic error goes

**Research note · Graviterra · 19 December 2026**

In the seven-question problem every pair of different questions belongs to a triple completed by their XOR. There are seven such triples, called lines. Suppose every independent set of three questions splits the entire finite abelian group into three coordinates. How far must the third question on a line fall outside the sum of the first two?

**The errors on the seven lines together determine the doubled input.** This gives an exact optimum, a classification of equality, and a way to see why increasing arithmetic depth has different effects on raw subgroups and on Gaussian flags.

| Two point groups with 16 bits each | Least total error | Least possible largest error |
|---|---:|---:|
| Eight cyclic factors of order 4 | 8 bits | 2 bits |
| One cyclic factor of order 512 and seven of order 2 | 8 bits | 8 bits |

The first group can distribute the cost across the seven lines. The second has an indivisible eight-bit cost. [Decoder and exact formula](Packing.md) · [All minimum-total arrangements](Equality.md) · [Subgroups with imperfect frames](Depth.md)

## Four bits expose a different obstruction

[**Exactly which seven containment errors can occur?**](FourBits.md) Keep one rank-$k$ subspace per fair question, exact independent four-bit frames and the XOR inclusions. In each of seven planes a question depends only on three coordinates. How much of its subspace can lie outside their span?

The seven integer ranks are possible over a sufficiently large characteristic-two field **exactly when** each lies between zero and $k$ and every six sum to at least $k$. The smallest worst rank is $\lceil k/6\rceil$ and the smallest total is $k+\lceil k/6\rceil$. One construction attains both for the fixed seven tests. Exact containment everywhere is impossible even for equal-sized blocks. This is a different optimization from the finite abelian line errors above.

## What this changes for the Gaussian construction

The [seven-reading construction](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/seven-closure/SEVEN.md) measures the limiting error of filtrations after taking large tensor powers. The subgroup theorem measures the cost **before** such a passage to flags. These quantities can behave differently.

1. [A uniform construction on eight outcomes](Uniform.md) handles all 35 balanced questions and all 105 pair matchings, using a single rational rank geometry with exact disjoint matrix independence. The underlying construction uses the earlier written depth theorem.
2. [The conditional grid](Conditional.md) shows what the missing unequal-block partitions demand. Two matchings agreeing on exactly two edges must have pairing $3/2$. The uniform construction gives one.
3. [The rank obstruction](Obstruction.md) bounds the mean pairing by $107/72$ for one equal-rank subspace per question with the stated frame and incidence laws. The argument uses six sets of twelve tests. The [stability proof](Robust.md) extends the bound to sublinear errors in those laws. The [doubling estimate](Depth.md) transfers the exclusion to finite abelian groups. The constant $1/72$ is a lower bound on the mean shortfall. Its optimality is open.

The original Gaussian laws allow a flag to have many cuts. They do not require its covariances to come from a single common configuration of subgroup intersections. The [fixed-split construction](../threshold/Arithmetic.md) realizes 19 grids with exact disjoint independence. The [median criterion](../threshold/Median.md) describes the remaining extension test given a coherent uniform model on all supports. None of these results is a counterexample to the unrestricted existence statement in [*Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11).

## Verification and scope

The mathematical notes are written proofs. The table identifies the parts independently replayed by the Lean kernel. In particular the subgroup decomposition classification, the reduction from frames to the 72 ranks, the stability arguments and the construction of Gaussian flags are not end-to-end Lean theorems.

| Lean source | Kernel-checked content |
|---|---|
| [FanoDecoder](lean/TetraStereo/Combinatorics/FanoDecoder.lean) | Recovery and additive factorization through the seven error subgroups from the projection equations |
| [FanoEquality](lean/TetraStereo/Combinatorics/FanoEquality.lean) | Endomorphism identity evaluated at a point and determinant patterns for the seven lifts |
| [FanoLength](lean/TetraStereo/Combinatorics/FanoLength.lean) | Finite abelian group doubling estimates, including the ambient bound $21i+10j$ |
| [FourBits](lean/TetraStereo/Combinatorics/FourBits.lean) | Agreement through a shared axis, projection to six ranks and the contradiction from exact containment, given chart data |
| [SevenRanks](lean/TetraStereo/Combinatorics/SevenRanks.lean) | Optimal worst and total integer ranks for the seven inequalities. Realization by frames is a written proof |
| [GridMetric](lean/TetraStereo/Combinatorics/GridMetric.lean) | Forced square side and overlap from the metric hypotheses, and normalization of the rank inequality |
| [GridDefect](lean/TetraStereo/Combinatorics/GridDefect.lean) | The sum of 72 ranks is at least $37k$ under the stated coordinate hypotheses |

[Kernel replay and axioms](evidence/kernel.log) · [Cyclic lifts](evidence/depth.log) · [Eight-outcome checks](evidence/finite.log)

From this directory run the two finite checks with Python 3.10 or later. They use only the standard library.

~~~sh
python3 -B check_depth.py
python3 -B check_grid.py
~~~

For Lean use a prepared Stereolib checkout with the pinned toolchain, Mathlib cache, bounded helper and a systemd user manager supporting memory cgroups. Read its build instructions first. The initial command only checks the plan. The second builds and replays the seven individual modules serially, each in a fresh 4 GiB scope with zero swap allowed. The script creates an isolated project under the prepared checkout's temporary directory and reuses its cached dependencies.

~~~sh
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
~~~
