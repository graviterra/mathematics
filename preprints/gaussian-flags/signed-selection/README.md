# Every pair of primitive signed readings from one rank table

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

A bit gives two partitions. One asks which half of the cube contains a point. The other pairs that point with its neighbor across the bit. A controlled flip changes **different partitions** for the two signs. It moves the target's half partition and fixes both controls' halves. It fixes the target's pairing and moves both controls' pairings. Lean checks [all six cases](lean/TetraStereo/Combinatorics/SignedOrbit.lean#L322) at every rational threshold. This is a statement about the labels, before taking ranks.

**The conditional theorem.** Suppose the signed numerical tests are approximately feasible on every finite prefix. Lean then constructs **one rank table** with exact disjoint matrix products, simultaneous relabeling, both gate intersections of rank one half and exact replication by grid limits. For **every pair of primitive signed readings**, even on overlapping sets of bits, Lean derives a joint Gaussian law agreeing with the table. No correlation or joint measure is given in the tests for incomparable readings.

[Signed theorem](lean/TetraStereo/Combinatorics/SignedPairs.lean#L67) · [Exact output](lean/TetraStereo/Combinatorics/SignedSelection.lean#L80) · [Harmonic input](lean/TetraStereo/Combinatorics/HarmonicSelection.lean#L73) · [Combined reproduction archive](reproduction.zip)

## Why two copies suffice for a pair

Put both readings on a common finite set of bits. [FreshOrbit](lean/TetraStereo/Combinatorics/FreshOrbit.lean) finds a single finite permutation that sends this whole set to a disjoint copy. It preserves the agreement relations on the block and its complement. This matters for the pairing sign, which remembers all the other bits.

Take the intersection of the two original cuts. [TwinPlacement](lean/TetraStereo/Combinatorics/TwinPlacement.lean) uses the same copy map for both. The expression has two marks with two copies each. Its mesh allowance is exactly $4/m^2+4/m$. [CopyPair](lean/TetraStereo/Combinatorics/CopyPair.lean) identifies the two compiled grids with the ones in the probability proof, and the one-by-one matrix box with ordinary intersection in rank. Thus the [joint law theorem](../rank-realization/lean/TetraStereo/Combinatorics/MarginalGaussian.lean) applies [to every pair](lean/TetraStereo/Combinatorics/SignedPairs.lean#L45).

The rank table is common to all these pairs. Each probability measure is constructed for one pair. No assertion of a simultaneous classical coupling across all labels is needed.

## What goes into the table

* [SignedSelection](lean/TetraStereo/Combinatorics/SignedSelection.lean) generates the tests for the actual two orbits on countably many bits. These include standard normal tails, the opposite law on each bit, and the two controlled-flip tests. [BlockProgram](lean/TetraStereo/Combinatorics/BlockProgram.lean) imposes the row and column products on disjoint supports and carries them to limits with disjoint approximations at every stage.
* [GateLimit](lean/TetraStereo/Combinatorics/GateLimit.lean) takes the join of the full rectangles passing the zero test. Factorial meshes eventually contain every rational threshold. Modularity gives the limit of the intersection ranks without assuming that arbitrary subspaces distribute over joins.
* [CopyGrid](lean/TetraStereo/Combinatorics/CopyGrid.lean) compares rational sums with a rational threshold times the square root of an arbitrary copy count. [TermReplication](lean/TetraStereo/Combinatorics/TermReplication.lean) passes to the completed rank geometry for every finite term, counting repeated marks. Separate blocks may have different positive copy counts, fixed for each experiment.
* [RankClauses](lean/TetraStereo/Combinatorics/RankClauses.lean) and [exactTable](lean/TetraStereo/Combinatorics/SignedSelection.lean#L129) prove that approximate finite feasibility is equivalent to satisfying all the numerical clauses exactly on one table. For a prefix of length $n$ the error allowance is $1/(n+1)$ after clearing denominators. This uses classical enumeration and exact floors of real numbers. It gives no effective feasibility algorithm.

## Where the existence proof stands

[From harmonic stages](lean/TetraStereo/Combinatorics/HarmonicSelection.lean#L109) is a second route to the conditional theorem. The supplied stage tables must respect disjoint products and the signed action, with nested cuts and the indicated one-bit harmonic laws. Two further inputs carry the main geometric work.

1. For each sign, provide a [common upper bound on the join rank](lean/TetraStereo/Combinatorics/SignedStages.lean#L96) tending to one half, and control how far each grid falls below it. Lean deduces the intersection estimate. The separate masses alone would leave the overlap undetermined.
2. For each replication test, [match the original and grid-substituted whole term ranks](lean/TetraStereo/Combinatorics/HarmonicSelection.lean#L36) to a common comparison geometry. Supply the two marginal ranks and the intersection rank for each compared mark, the moment assumptions and the single-mark mesh estimates. The auxiliary coupling's levels and counts may be chosen freely if those identities hold. Lean propagates the estimates through the term and proves finite feasibility.

**Still open in Lean.** We have not constructed these witnesses from the [external represented seed](../coherent-uniform/Consistency.md) or independently established finite feasibility. The upstream project was not rebuilt. Further work must identify the grid limits with metric sums, prove the needed chart, angle and midpoint laws on this geometry and place arbitrary finite alphabets compatibly. The [full path construction](../coherent-uniform/Construction.md) remains a written argument.

## Replay

The [archive](reproduction.zip) contains two sibling directories. Extract into an empty directory and use a prepared checkout as described in the [base instructions](../rank-realization/#replay). Set `LEAN_PACKAGE_CACHE` if the prepared dependencies reside elsewhere.

```sh
cd signed-selection
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

The first replay command inspects all 87 plans. With `--run` the helper checks them again, then builds and kernel-replays one named target at a time under an aggregate 4 GiB limit with swap disabled. The [13 added modules](evidence/kernel.log) and [74 base modules](../rank-realization/evidence/kernel.log) passed in focused runs in the same isolated project. All 357 printed axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. The largest recorded peak was 655,794,176 bytes with zero swap. The extracted sources were compared byte for byte with the replayed sources.
