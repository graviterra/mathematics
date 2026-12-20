# Different finite maps, one Gaussian reading

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

A coin and a dial with three settings give six possible outcomes. [Two binary implementations](../alphabet-routes/) of the same coin flip disagree on some strings at **every** finite stage. Does that change the answer when a Gaussian reading uses more and more bits?

**The two limiting readings are exactly equal** for every [signed table](../signed-selection/) and every sequence of charts with the energy bounds below. [Lean puts the finite disagreement and the limiting equality in one statement](lean/TetraStereo/Combinatorics/StableReadings.lean#L37). The equality holds in the same metric space, so it survives comparison with any other reading there. Equal one-dimensional distributions alone would give no such guarantee.

[Five main theorems](lean/TetraStereo/Combinatorics/StableReadings.lean) · [Verification log](evidence/kernel.log) · [Source and replay archive](reproduction.zip)

## How much error can a bit cause?

Ask two balanced yes-or-no questions on the same finite binary cube. Write r for the fraction of inputs on which the answers differ and d for the metric distance between their positive, zero-threshold readings. Then

$$
d^4 \le 2^{21} r.
$$

[This bound](lean/TetraStereo/Combinatorics/StableReadings.lean#L14) is uniform in the size of the cube. We make no claim that its constant or exponent is optimal. The proof derives continuity from the signed table. It requires no separate continuity, selector or median-overlap hypothesis.

### One split suffices

Take q = 4ᵏ contexts, with k positive. The observation B reports the context and a bit P. A reports the same thing except in context zero, where it reports a fresh bit X instead of P. Let W reveal B and X. Let V reveal B and a bit that is X in context zero and another fresh bit Y elsewhere.

1. **Separate the two refinements.** Give each context its own fresh bit. Compare the selected bit with each fixed bit, always revealing B. [Symmetry](lean/TetraStereo/Combinatorics/SwitchingOrbit.lean) gives the same distance each time. The sum of all fixed readings is [invariant](lean/TetraStereo/Combinatorics/SwitchingTotal.lean). Superadditivity of the pairing gives an [average squared distance](lean/TetraStereo/Combinatorics/SwitchingAverage.lean) at least as large as for one fixed choice. [Folding the unused choices](lean/TetraStereo/Combinatorics/SwitchingFold.lean) gives d(W,V)² ≥ 2 − 2/q.
2. **Use the symmetry twice.** Let H reveal B, X and Y. The midpoint of B and H is at squared distance 1/2 from both W and V. The exceptional exchange of P and X [fixes W, V and both signed directions of H](lean/TetraStereo/Combinatorics/SwitchingFix.lean). So the midpoint of A and H satisfies the same two tests. The midpoint inequality bounds the squared distance between these two midpoints by 2/q. [Translation and scaling](lean/TetraStereo/Combinatorics/OneSplit.lean) make this exactly one quarter of d(A,B)². Thus **d(A,B)² ≤ 8/q**. This replaces the [earlier doubling argument](../automatic-median/Proof.md).
3. **Remove the context.** Use two independent controls of size q. Flip a bit only when both controls vanish. Drop the auxiliary positions before canceling the controls. The mismatch fraction is 1/q², and [the squared distance is at most 128/q](lean/TetraStereo/Combinatorics/SwitchingAutomatic.lean). [Finite permutations and the triangle inequality](lean/TetraStereo/Combinatorics/FairBridgeHolder.lean) extend this to arbitrary rates.

## Why the error does not multiply by the number of bits

[Two parity changes using one spare bit](lean/TetraStereo/Combinatorics/PositiveMoment.lean) prove that every cross covariance of positive bits is nonnegative. Every finite row and column of their [cross-covariance matrix](lean/TetraStereo/Combinatorics/PositiveRows.lean) sums to at most one. The two coordinate systems can be dependent.

Give bit i a signed weight xᵢ. Translate all weights by the same b so yᵢ = xᵢ + b is nonnegative. Translation preserves distance. Let E be the sum of yᵢ² and let L be the sum of yᵢ²rᵢ, where rᵢ is the fraction on which the two inverse encodings give different answers at position i. For the distance D between the full readings, [the weighted estimate](lean/TetraStereo/Combinatorics/FairBridgeWeighted.lean) gives

$$
D^2 \le 1024\sqrt{2 E L}.
$$

If the original and translated energies stay bounded and L tends to zero, the squared distance tends to zero in the [ordinary sense](lean/TetraStereo/Combinatorics/FairBridgeMean.lean). Hence the readings [coincide in the passage space](lean/TetraStereo/Combinatorics/StableReadings.lean#L22). This criterion permits some individual answers to be wrong everywhere, provided their total translated energy vanishes.

## What the product theorem covers

Fix a finite product of nonempty finite alphabets. Encode each factor in a disjoint block and compare the separate relabelings with the route through the whole alphabet. At each stage the placement, starting chart and coefficients are shared by the two routes. All of these, and the component permutations, may change with the stage. The [common image estimate](lean/TetraStereo/Combinatorics/FrameRouteCommon.lean) bounds every answer mismatch by the same exceptional fraction. That fraction tends to zero.

The [product theorem](lean/TetraStereo/Combinatorics/StableReadings.lean#L30) uses the energy bounds above. In particular they hold when the absolute weights are bounded by M divided by the square root of the word length, with M fixed. The [path theorem](lean/TetraStereo/Combinatorics/StableReadings.lean#L45) applies this to transported equal-cell paths **on the encoded binary blocks**, with this bound on loss times. The local route acts separately on each factor. Readings kept on disjoint bit supports retain [exact rank independence](../rank-limits/). A starting chart that mixes factors need not have this property.

## The separate existence question

An [intrinsic path table](lean/TetraStereo/Combinatorics/FrameBridgeTable.lean#L32) suffices for [finite harmonic feasibility](lean/TetraStereo/Combinatorics/FrameBridgeBase.lean#L53). Its existence is [equivalent](lean/TetraStereo/Combinatorics/FrameBridgeEquivalence.lean) to a coded base with the specified neutral flag whose flags agree on codes representing the same path. A [normalization argument](lean/TetraStereo/Combinatorics/FrameBridgeTotal.lean) recovers total mass one for the supported cross laws.

The external represented input still has to supply a rational rank geometry, compatible cuts and motions, exact products on disjoint blocks, joint convolution and one-bit moments. This release does not construct that input from scratch. Moving from an arbitrary original path to compatible encoded paths, checking all replication data and completing the full path axioms also remain separate from the product comparison.

## Verification

The [55 focused replays](evidence/kernel.log) report 198 axiom checks using only propext, Classical.choice and Quot.sound. The largest recorded memory peak was 1,290,162,176 bytes with zero swap. The archive includes the six preceding source packages, totaling 312 proof modules and 1,196 cumulative axiom reports. It excludes compiled dependencies.

Extract the archive and use a prepared Stereolib checkout with the pinned Lean 4.28 and Mathlib dependencies. The first script invocation checks the individual plans. The second builds and kernel-replays one target at a time under a 4 GiB aggregate memory cap with swap disabled.

```sh
cd bit-stability
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

Set REPLAY_TMPDIR to choose the scratch filesystem and LEAN_PACKAGE_CACHE to select a prepared dependency cache.
