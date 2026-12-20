# What survives when the coordinates change?

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

Start with eight equally likely outcomes. At first you can tell all eight apart. Then you see four pairs, then two groups of four, then one group. Number the outcomes with three bits so each step forgets a bit. **With the placement and reference frame fixed, every numbering adapted to this path gives the very same flag.**

Suppose the bits disappear just after times 3, 2 and 1. The reading has variance **14**. If the same chain loses them just after 4, 2 and 1, the squared distance between the two readings is **1**. Adding the same time to every loss on both paths preserves that distance. The shift law even works for paths that cannot share a chart.

[Path theorems](lean/TetraStereo/Combinatorics/GridUniformPaths.lean) · [Gaussian limits](lean/TetraStereo/Combinatorics/GridPathPairLimit.lean#L87) · [Exact matrix products](lean/TetraStereo/Combinatorics/GridMovingProduct.lean#L66) · [186-module archive](reproduction.zip)

A flag records the subspace retained at each score threshold. The rank of the intersection of two cuts gives a joint upper-tail probability. These results start with one [signed rank table satisfying Output](../signed-selection/lean/TetraStereo/Combinatorics/SignedSelection.lean#L80). This includes primitive marginals, the signed action, two median intersections, disjoint matrix products and replication.

## Which paths are covered?

Choose 2ⁿ outcomes, a reference bijection to n-bit words and n distinct bit positions. At each threshold every cell must have equal size. The [path hypotheses](../rank-realization/lean/TetraStereo/Combinatorics/CubeAdaptPaths.lean#L47) allow simultaneous losses, negative times and zero.

| Lean result | Scope |
|---|---|
| [A well-defined reading](lean/TetraStereo/Combinatorics/GridUniformPaths.lean#L19) | Every adapted numbering gives the same flag. Changing the reference frame can move it. |
| [Squared Euclidean distance](lean/TetraStereo/Combinatorics/GridUniformPaths.lean#L24) | If every partition of either path is comparable with every partition of the other, add the squares of the differences between corresponding loss times. |
| [Centered normal marginal](lean/TetraStereo/Combinatorics/GridUniformPaths.lean#L40) | The variance is the sum of squared bit loss times. |
| [Joint Gaussian law](lean/TetraStereo/Combinatorics/GridUniformPaths.lean#L45) | Any two such paths in the same table, including different sizes and overlapping supports. [Disjoint supports](lean/TetraStereo/Combinatorics/GridUniformPaths.lean#L49) give the exact product of the marginals. |
| [Relabeling, positive scaling and common shifts](lean/TetraStereo/Combinatorics/GridUniformPaths.lean#L57) | Relabeling transports the flag by the induced action. A shift adds the constant-time reading. Common shifts preserve distance on the same reference cube. |

## Why the coordinates are Euclidean

A positive bit groups outcomes by that bit. Its negative groups them by all the other bits. The [one-bit law](lean/TetraStereo/Combinatorics/GridAxis.lean) forces their metric sum to be zero.

For a pair of opposites A and A′, [cancellation through B](lean/TetraStereo/Combinatorics/GridOppositeCut.lean#L42) holds precisely when their two cross moments against B sum to zero. This gives opposites of sums on orthogonal blocks. Superadditivity gives a lower bound for the cross moment of two weighted sums. Reversing every sign in one sum forces the matching upper bound. The [dot product](lean/TetraStereo/Combinatorics/GridFlat.lean#L73) and [Euclidean chart](lean/TetraStereo/Combinatorics/GridFlat.lean#L90) follow for all real weights. No associativity across arbitrary flags is assumed.

[Transport to any triple](lean/TetraStereo/Combinatorics/GridStandard.lean) uses the three-bit flip proved in the [harmonic construction](../harmonic-witnesses/). The [padded action](lean/TetraStereo/Combinatorics/GridCubePad.lean) borrows a coordinate outside the finite chart. This realizes the hypotheses of the [uniform path argument](../rank-realization/lean/TetraStereo/Combinatorics/CubeChartPaths.lean) on actual flags.

## What happens at a limit?

For scores x and y, their squared difference is the area of a square with opposite corners (x,x) and (y,y). To decide whether a point lies inside the square, compare each score with two thresholds. This turns the [expected square](lean/TetraStereo/Combinatorics/GridPathLayers.lean#L104) into an integral of ranks. [Fatou’s lemma](lean/TetraStereo/Combinatorics/GridPathFatou.lean) converts convergence of the cuts of a Cauchy sequence into metric convergence.

The [metric closure of the generated readings](lean/TetraStereo/Combinatorics/GridPathPairLimit.lean#L55) is complete. It is closed under [nonnegative scaling, sums, midpoints and relabelings](lean/TetraStereo/Combinatorics/GridPathHull.lean). **Every pair in the closure still has a centered Gaussian law**, even for a singular pair. The proof freezes one of two independent copies. A rectangle test of the sum becomes a translated rectangle test of the remaining copy. Replacing both copies therefore costs [at most twice the uniform rectangle error](lean/TetraStereo/Combinatorics/GridPathDouble.lean#L65). The exact two-copy equation passes to the limit. A common classical joint distribution of all readings is outside this claim.

**The zero-variance exception matters.** Scale a standard normal reading by 1/k for positive integers k. The readings approach zero, but every median cut has rank one half. The zero flag keeps everything at threshold zero. In fact [convergence of all cuts to those of the origin](lean/TetraStereo/Combinatorics/GridPathComplete.lean#L114) for centered Gaussian readings requires eventual equality to the origin. The [moving-cut proof](lean/TetraStereo/Combinatorics/GridMovingCut.lean) uses literal full and empty cuts there.

## Exact independence with changing supports

Each of two families has a common sequence of finite supports. At stage k, the two supports must be disjoint. A coordinate can belong to the left family at one stage and the right family at another. The support sizes can grow without bound.

Each reading must be the metric limit of expressions on its assigned supports. [Cauchy sequences suffice](lean/TetraStereo/Combinatorics/GridMovingProduct.lean#L51). Take any real thresholds, then any finite diagram of sums and intersections of subspaces, images and inverse images under rational matrices within each family. The [rank of the matrix product space](lean/TetraStereo/Combinatorics/GridMovingProduct.lean#L66) is exactly the product of the resulting ranks. The proof keeps the stage index when choosing local approximations on the two sides.

## Remaining obligations

[Finite feasibility](../harmonic-witnesses/lean/TetraStereo/Combinatorics/SeedSelection.lean#L15) supplies a signed table from a [fixed geometry](../harmonic-witnesses/lean/TetraStereo/Combinatorics/SeedBase.lean#L74). Instantiating that geometry from the external represented model remains open in Lean. For [general finite alphabets](../coherent-uniform/Alphabets.md), we still need compatible Cauchy approximations of unequal-cell paths, independence from coding choices and all remaining path identities. The completion theorem applies once such approximations have been constructed.

## Verification

[24 additional kernel replays](evidence/kernel.log) include 110 axiom reports using at most propext, Classical.choice and Quot.sound. The peak recorded for these modules was 607,182,848 bytes with zero swap. The [archive](reproduction.zip) contains all 186 modules and 733 printed axiom reports across four directories. It includes the sources and replay logs, with compiled dependencies supplied separately.

From the extracted archive, use a prepared Stereolib checkout with the matching Lean 4.28 toolchain, Mathlib cache, build helper and manifest. The first script invocation checks the plans. The second also builds and kernel-replays each named target under a shared lock in a systemd scope with a 4 GiB aggregate memory limit and zero swap.

```sh
cd uniform-paths
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

Set REPLAY_TMPDIR to choose the scratch directory and LEAN_PACKAGE_CACHE to select a prepared dependency cache.
