# What survives when you copy the whole experiment?

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

Take a coin and a three-position dial. One observer forgets the dial first. Another forgets the coin first. They see the **same** six outcomes and their partitions are incomparable. Make four independent copies of the whole experiment. For each observer, sum their four readings and divide by two.

**Given the signed table, every matrix test described below has exactly the same rank before and after this replacement.** Both observers share the same four copies. Each copy can use its own numbering of the six outcomes, provided both observers use it.

[Main Lean theorem](lean/TetraStereo/Combinatorics/LossAlphabetReplication.lean#L27) · [Tests on sums](lean/TetraStereo/Combinatorics/SampleExpressions.lean) · [Kernel log](evidence/kernel.log) · [Replay archive](reproduction.zip)

## What the test can see

A reading gives a subspace at each real threshold. Its rank is a normalized dimension. A test can repeat readings, intersect their subspaces, take spans, and use images and inverse images under rational matrices of any finite dimensions. The [rank equality](lean/TetraStereo/Combinatorics/SampleDiagram.lean#L33) includes both rational and real thresholds.

Before taking the cuts, each tested column can itself be any finite expression in the readings using zero, nonnegative scaling and bracketed metric sums. Columns may mix several source blocks. The proof respects the specified parentheses without assuming associativity.

Choose any positive finite number of source blocks. Each block has a nonempty finite alphabet, a coding clock and any family of [equal-cell paths](../finite-paths/). The groups at each threshold must have equal sizes. Choose a positive integer qⱼ for each block j. The replacement for each reading in that block is

$$
X_i \longmapsto \frac{1}{\sqrt{q_j}}\left(X_{i,1}\boxplus \cdots \boxplus X_{i,q_j}\right).
$$

The sum follows the [specified list order](lean/TetraStereo/Combinatorics/SampleMean.lean#L19). Each copy uses its source alphabet and clock, with one permutation for all the paths in that copy. The source blocks are mutually disjoint. The output blocks are also mutually disjoint. Outputs may reuse input positions. [Entirely fresh outputs](lean/TetraStereo/Combinatorics/LossReplication.lean#L65) are always possible. The [disjoint-support theorem](../finite-paths/lean/TetraStereo/Combinatorics/LossGridBlocks.lean#L51) supplies exact rank independence across disjoint blocks. Within a block the readings can share information.

## Why the proof works

1. **Use one plan for the whole test.** The [layout](lean/TetraStereo/Combinatorics/CopyLayout.lean) assigns each supported signed label to its source block. [Whole expressions](lean/TetraStereo/Combinatorics/BlockCopies.lean) follow the same plan. A [placement theorem](lean/TetraStereo/Combinatorics/LossReplication.lean#L51) allows different alphabets on overlapping subblocks for prescribed coordinate embeddings.
2. **Control the zero case.** A reading of limiting variance zero uses literal zero at every tested stage. For positive limiting variance the common filter discards stages of zero radius. [Radial adjustment respects copies](lean/TetraStereo/Combinatorics/SampleCopies.lean#L38). The [term comparison](lean/TetraStereo/Combinatorics/SampleDiagram.lean#L66) needs agreement for only finitely many occurrences at once.
3. **Mix the blocks before taking cuts.** [Expression evaluation](lean/TetraStereo/Combinatorics/SampleExpressions.lean#L51) commutes with copying and passage to the limit. Approximating [real thresholds from below](lean/TetraStereo/Combinatorics/PassageMotion.lean) preserves boundary mass.
4. **Renumber each output independently.** [One group action](lean/TetraStereo/Combinatorics/LossAction.lean) transports all the paths in a block. The [combined action](lean/TetraStereo/Combinatorics/SampleAssembly.lean) handles all outputs at once. The target can use a different valid digit code.

## Two sharp placement questions

**Can the placements be moved together?** For a finite family of bit views, two local positions must share an input bit exactly when they share an output bit. [This is necessary and sufficient for the coordinate transfer](lean/TetraStereo/Combinatorics/CopyLayoutOverlap.lean#L133), even for overlapping, repeated or nested blocks. The [rank consequence](lean/TetraStereo/Combinatorics/LossCoincidence.lean#L19) applies to arbitrary equal-cell paths. Distinct placement patterns need not give different numerical ranks.

**Does fixing the visible bits suffice?** A finite signed schedule is invariant under every finite cube relabeling that fixes its visible bits if and only if all its coefficients are nonnegative. For a negative coefficient, a spare-bit shear can keep the visible bit x unchanged while replacing a spare bit y by y XOR x. This changes which states are paired when x flips. A [cross moment detects the change](lean/TetraStereo/Combinatorics/LossRerouteSharp.lean#L84). The copying proof preserves agreement on the complement as well as the visible coordinates.

## What remains

The [signed table](../signed-selection/) supplies replication and independence for primitive bits. This proof lifts those laws to readings and expressions on finite alphabet blocks. It makes no assumption of a common classical joint Gaussian distribution for every reading.

For the full path statement in [Definition 4.1 of *Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11), both sides of a mixed test must be identified with readings of the corresponding product paths, consistently across changes of ambient support. That identification, the full ambient group action, general unequal-cell paths and the external represented input remain open in this formalization. The metric here uses bits.

## Verification

All 27 new modules passed focused builds and separate kernel replays. The 87 axiom checks used only propext, Classical.choice and Quot.sound. The largest recorded peak was 610,766,848 bytes with zero swap. The nine-package archive includes 374 Lean source modules and 1,396 cumulative axiom reports.

Extract the archive. Use a prepared Stereolib checkout with the pinned Lean and Mathlib dependencies. The first script invocation checks plans. The second compiles and replays one selected module at a time under an aggregate 4 GiB memory cap with swap disabled.

```sh
cd replication
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

Set REPLAY_TMPDIR to choose the scratch filesystem and LEAN_PACKAGE_CACHE to select the prepared dependency cache.
