# A reading for every finite equal-cell path

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

Take a coin and a three-position dial. Just after time 1 you forget the dial setting, leaving two groups of three outcomes. Just after time 3 you forget the coin too. If the dial is numbered differently under heads and tails, can that affect the Gaussian reading?

**For a fixed signed table, clock and placement, every valid digit encoding of the same path gives exactly the same reading.** This works for every nonempty finite alphabet, including those whose size has odd prime factors. [Lean proves independence of the encoding](lean/TetraStereo/Combinatorics/LossGridIntrinsic.lean#L67) even when one representation splits a simultaneous loss into several digits.

[Reading and metric](lean/TetraStereo/Combinatorics/LossGridReading.lean) · [Independence](lean/TetraStereo/Combinatorics/LossGridBlocks.lean) · [Kernel log](evidence/kernel.log) · [Replay archive](reproduction.zip)

## What is a path?

A path records which outcomes become indistinguishable as a threshold increases. It starts with all outcomes separate and ends with a single group. At any one threshold the groups must all have the same size. A distinction is still present at its loss time. Signed loss times and ties are allowed.

One [digit for each distinct loss](lean/TetraStereo/Combinatorics/ChainFactorPath.lean) suffices. Each digit has as many values as there are smaller groups merging into one larger group. The [reduced list of sizes and times](lean/TetraStereo/Combinatorics/ChainFactorReduced.lean) is determined by the path. There is still freedom to [rename a digit using previously revealed digits](lean/TetraStereo/Combinatorics/ChainFactorTriangular.lean).

## How far apart are two readings?

Suppose all the partitions of both paths form one chain under refinement. Then one [common digit chart](lean/TetraStereo/Combinatorics/ChainFactorCommon.lean) works for both. If digit i has dᵢ values and the two loss times are xᵢ and yᵢ, Lean proves

$$
D^2 = \sum_i \log_2(d_i)(x_i-y_i)^2.
$$

The [cross moment](lean/TetraStereo/Combinatorics/LossGridReading.lean#L43) uses xᵢyᵢ in place of the squared difference. For example, moving only the dial loss from time 1 to time 2 gives squared distance log₂ 3. Moving only the coin loss from time 3 to time 4 gives squared distance 1.

[Equal readings force equal paths](lean/TetraStereo/Combinatorics/LossGridReading.lean#L55) under the same chain condition. Any finite expression using zero, nonnegative scaling and metric addition on a nonempty family in one chain has a [unique path realizing its pairwise loss formula](lean/TetraStereo/Combinatorics/LossAddFormula.lean). More generally any monotone function of the losses gives a [unique path of partitions](lean/TetraStereo/Combinatorics/ChainFactorCombine.lean). Only the specified arithmetic operations are identified here with operations in the metric space.

## Why the code disappears

1. **Encode separately.** Each digit receives a block of bits from the [common clock](../alphabet-routes/). Each bit gets the digit's loss time divided by the square root of the word length. The blocks fit exactly on the reference cube, with [no spare bits](lean/TetraStereo/Combinatorics/LossGridCode.lean).
2. **Check every threshold at once.** On words retained by both codes, [the binary comparisons recover the original comparisons](lean/TetraStereo/Combinatorics/LossGridDecode.lean) letter by letter. This works for ties and negative times.
3. **Extend a partial match.** On two equal-size binary cubes, preserving and reflecting every threshold relation on **strictly more than half the leaves** forces matching level sizes. The partial match [extends over both whole trees](lean/TetraStereo/Combinatorics/TreeExtendMajority.lean). At [exactly half](lean/TetraStereo/Combinatorics/TreeExtendSharp.lean#L62) two paths can agree on the selected leaves while only one has an intermediate level. This threshold concerns finite extension on dyadic carriers.
4. **Pass to one value.** The retained fraction tends to one. The [coding stability theorem](../bit-stability/) controls the remaining error, and [the passage-space readings coincide](lean/TetraStereo/Combinatorics/TreeExtendReading.lean). For the distance formula each digit's bit count divided by word length converges ordinarily to log₂ of its size.

## Independence and scope

The readings share one ambient rank geometry. [Every pair has a Gaussian law](lean/TetraStereo/Combinatorics/LossGridBlocks.lean#L76), including pairs outside a common chain. Tag the bit positions by block at every stage. [Disjoint tag sets retain exact rank products](lean/TetraStereo/Combinatorics/LossGridBlocks.lean#L51) for the supported samples and their generated closures, for both rational and real cut tests. This is stronger than a zero-covariance check. A common classical joint law for every reading is a separate question.

The construction starts with a [signed table](../signed-selection/). Its external represented input remains open. The proof compares encodings for a fixed clock and placement. Arbitrary changes of ambient support, simultaneous replication identities for the full matrix language and the remaining realization requirements still need a complete argument. The metric formula and separation theorem require a common chain. No general separation result for incomparable paths is claimed.

## Verification

The [35 focused builds and kernel replays](evidence/kernel.log) report 113 axiom checks using only propext, Classical.choice and Quot.sound. The largest recorded peak was 788,594,688 bytes with zero swap. The archive contains eight source packages, 347 Lean proof modules and 1,309 cumulative axiom reports. Compiled dependencies are excluded.

Extract the archive and use a prepared Stereolib checkout with the pinned Lean 4.28 and Mathlib dependencies. The first script invocation checks individual plans. The second builds and kernel-replays one target at a time under a 4 GiB aggregate memory cap with swap disabled.

```sh
cd finite-paths
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

Set REPLAY_TMPDIR to choose the scratch filesystem and LEAN_PACKAGE_CACHE to select a prepared dependency cache.
