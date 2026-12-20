# A six-way choice and two ways to flip it

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

Imagine a coin and a three-position dial. Together they have six outcomes. To reverse the coin, either flip it directly or rename all six outcomes by exchanging heads and tails at each dial setting. On ordinary outcomes those instructions mean exactly the same thing.

Now encode long sequences of outcomes into binary strings. **Our two implementations of the flip differ at every finite stage, yet the fraction of strings on which they agree tends to one.** Lean proves both halves in [one theorem](lean/TetraStereo/Combinatorics/RadixSix.lean#L65).

This distinction matters when copying a Gaussian experiment. The local implementation can act on one block without touching its neighbors. The global implementation can also express changes of coordinates that mix blocks. Requiring the two implementations to coincide everywhere would discard a construction that has exact composition and vanishing disagreement.

[Kernel log](evidence/kernel.log) · [Reproduction archive](reproduction.zip) · [Parent construction](../rank-limits/)

## Why they always differ

Read the first letter of each encoded word. The words we keep are closed under all permutations of the six letters, applied in the same way at every position. Therefore each first letter occurs equally often. The number of saved words is [divisible by six](lean/TetraStereo/Combinatorics/RadixRemainder.lean#L44). The binary cube has a power of two points, so some are left over.

The global action fixes every unused point of its reference cube. A change of coordinates carries those fixed points along. The separate binary carrier uses every point. Its [coin flip has no fixed point](lean/TetraStereo/Combinatorics/RadixSix.lean#L16), even when paired with the identity on the dial. This argument works for any fixed-point-free change on a binary factor when the total alphabet size has an odd prime divisor. It concerns the two actions defined here.

## How disagreement can vanish

Use a single sequence of word lengths n(k) greater than k and an integer bit budget b(k,d) for an alphabet of size d. The following hold simultaneously.

| Rule | Guarantee |
|---|---|
| [Binary factor](lean/TetraStereo/Combinatorics/RadixWidth.lean) | b(k,2) = n(k) at every stage. |
| [Products](lean/TetraStereo/Combinatorics/RadixWidth.lean#L25) | b(k,ad) = b(k,a) + b(k,d) for all positive integers a and d at every stage. |
| [Capacity](lean/TetraStereo/Combinatorics/RadixWidth.lean#L53) | For each fixed d, the ratio of 2 raised to b(k,d) to d raised to n(k) tends to one. |

The arithmetic trick is to subtract two rounding errors. For each integer m, collect the fractional parts of m log₂ d for all d into a point in a countable product of closed unit intervals. Take a [convergent subsequence](lean/TetraStereo/Combinatorics/RadixClock.lean#L38). Subtract the earlier integer budgets from the later ones at two indices that grow far apart. The absolute bit error tends to zero for each fixed prime. Sum those budgets over the prime factors of a composite alphabet with multiplicity. This makes the product identity exact. The construction gives no effective rate.

The binary cube can be slightly too small. Start with as many words as fit. Remove the entire orbit of each missing word. This [costs at most the group size times the original shortfall](lean/TetraStereo/Combinatorics/RadixCore.lean#L23). For a fixed alphabet the group size is constant. The retained fraction tends to one [among words and among bit strings](lean/TetraStereo/Combinatorics/RadixAction.lean#L71).

## Which equalities hold where?

1. **On every binary string.** Encode each factor independently and [change the grouping](lean/TetraStereo/Combinatorics/RadixView.lean#L62) through the common reference cube. Between presentations of the same alphabet, going through an intermediate presentation [equals the direct route](lean/TetraStereo/Combinatorics/RadixRoutes.lean#L37) with the composite permutation. This includes the unused strings.
2. **On one invariant set of words.** For any fixed finite family of presentations, every alphabet permutation acts correctly on [one common set](lean/TetraStereo/Combinatorics/RadixAgreement.lean#L88). Its fraction tends to one. We mean the same permutation at every letter position.
3. **On one set of binary strings.** For every fixed finite product of nonempty finite alphabets, all changes acting separately on the factors [agree simultaneously](lean/TetraStereo/Combinatorics/RadixFactors.lean#L30) with their global implementations on a [fraction tending to one](lean/TetraStereo/Combinatorics/RadixFactors.lean#L54). This is an ordinary limit. The six-way example shows why exact agreement on every string would be stronger.

## Connection to the Gaussian proof

[Mixed-alphabet layouts](lean/TetraStereo/Combinatorics/RadixLayout.lean#L26) use the actual product carriers without extra padding. Each finite replication diagram with positive block and copy counts gets disjoint source and copy blocks, and [one word comparison](lean/TetraStereo/Combinatorics/RadixLayout.lean#L31) works for all encoded readings of that word. The earlier [signed-table replication theorem](../harmonic-witnesses/lean/TetraStereo/Combinatorics/AlphabetPlacementBlocks.lean) applies to admissible terms on such layouts under its signed-table hypothesis.

The combinatorial theorems above require no Gaussian seed. To transfer them to arbitrary Gaussian paths we still need a bound turning disagreement on few strings into small normalized metric error, including the approximation of unequal cells. We also still need the external represented seed in Lean. Neither step follows just from counting words.

## Verification

[Eleven focused kernel replays](evidence/kernel.log) produced 43 axiom reports with only propext, Classical.choice and Quot.sound. The largest recorded memory peak was 564,604,928 bytes with zero swap. The archive includes the five earlier source packages and this one, totaling 257 Lean proof modules and 998 cumulative axiom reports. Compiled dependencies are excluded.

Extract the archive. With a matching prepared Stereolib checkout and the Lean 4.28 Mathlib cache, use the following commands. The first replay invocation checks all individual plans. The second builds and kernel-replays each focused target under a shared lock and a 4 GiB aggregate memory cap with swap disabled.

```sh
cd alphabet-routes
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

Set REPLAY_TMPDIR for scratch space and LEAN_PACKAGE_CACHE to select a prepared dependency cache.
