# When two compound readings must be Gaussian

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

Choose two readings built by repeatedly adding and rescaling signed bit readings. They may use the same inputs, reuse a bit in one expression or group their sums differently. **In every table satisfying the signed tests, the two readings have a centered joint Gaussian rank law.** This covers every finite expression built from the zero reading, the two signed orbits, nonnegative scaling and binary metric sums. The placement of parentheses is part of the expression.

[Theorem and exact expression language](lean/TetraStereo/Combinatorics/GridMetricGenerated.lean) · [The fixed geometry assumed for existence](lean/TetraStereo/Combinatorics/SeedBase.lean#L74) · [75 kernel replays](evidence/kernel.log) · [Reproduction package](reproduction.zip)

A cut at threshold `t` keeps scores at least `t`. In this model a cut is a subspace. Its rank is the probability of keeping that score. The rank of an intersection of two cuts gives a joint upper-tail probability. This defines a probability law **for each pair**. The theorem does not supply a single classical probability space for all the readings.

## Why copying a sum is difficult

Consider the two expressions “add A to B” and “add A to C.” They share A. The inputs in each copy can be dependent. Different copies use disjoint blocks and satisfy the exact product equations for rational matrices.

The finite tests describe how to copy **individual inputs**. To prove Gaussianity for the two expressions we must copy each **whole expression**. Ordinary algebra would simply interchange the order of the additions. Here addition is defined by the geometry of subspaces, and arbitrary regrouping is unjustified.

1. The [midpoint inequality](lean/TetraStereo/Combinatorics/GridMetricCone.lean#L95) controls this addition even when the test point is outside the two readings’ chart. A [mixed-moment inequality](lean/TetraStereo/Combinatorics/GridMetricSwap.lean#L24) makes normalized copying [nonexpanding on centered readings](lean/TetraStereo/Combinatorics/GridMetricContraction.lean#L90).
2. For two expressions already matched with their copies, [joint ranks preserve their squared distance](lean/TetraStereo/Combinatorics/GridMetricDiagram.lean). The normalized copies of their sum lie within the two distance bounds for a midpoint between the doubled endpoints. Equality of the endpoint distance leaves exactly one possible midpoint. This [forces the two orders of summation to agree](lean/TetraStereo/Combinatorics/GridMetricRegroup.lean#L14).
3. Induction gives [simultaneous replication of whole expressions](lean/TetraStereo/Combinatorics/GridMetricWhole.lean#L73) at every real threshold, followed by arbitrary finite rational matrix operations. Each expression belongs to one source block. Different source blocks may have different positive copy counts.
4. For any two expressions choose a common support and a fresh second block. Their [two-copy test](lean/TetraStereo/Combinatorics/GridMetricWholePair.lean#L48) says that adding two independent copies of the pair and dividing by the square root of two preserves its law. Finite second moments and [the characteristic-function argument](../rank-realization/lean/TetraStereo/Combinatorics/ReplicationLaw.lean#L210) force a Gaussian law, including singular cases.

## A boundary that changes the answer

Take the two constant scores √2 and −√2. They sum to zero everywhere. At threshold zero a raw rational rectangle would require rational lower bounds no greater than the two scores whose sum is nonnegative. Only the exact irrational endpoints could do this. The [raw grid has rank zero and the closed sum has rank one](lean/TetraStereo/Combinatorics/GridMetricAtom.lean#L43).

The [closed grid theorem](lean/TetraStereo/Combinatorics/GridMetricArity.lean#L197) recovers the normalized iterated sum on nonempty disjoint axes by approaching the threshold from below. The raw grid suffices when no mass lies exactly at the threshold. For the controlled three-bit flip, [two replicated medians recover the entire sum](lean/TetraStereo/Combinatorics/GridMetricCopy.lean#L164) at every real threshold for each sign.

## What supplies the table

[Base.finite](lean/TetraStereo/Combinatorics/SeedSelection.lean#L15) constructs finite feasibility from one fixed, potentially atomic geometry. [Base.stage](lean/TetraStereo/Combinatorics/SeedStages.lean#L32) builds the harmonic readings. A [single relabeling](lean/TetraStereo/Combinatorics/SeedWire.lean#L27) aligns all source blocks with their zero-padded copies, including negative pairings. [Exact weight identities](lean/TetraStereo/Combinatorics/SeedPacked.lean) identify the resulting [comparison charts](lean/TetraStereo/Combinatorics/SeedAssembly.lean#L63). A [finite strip estimate](lean/TetraStereo/Combinatorics/SeedFunding.lean#L58) gives the grid error from disjoint products. Only the limiting law needs a density bound. The [two gate witnesses](lean/TetraStereo/Combinatorics/SeedTriples.lean#L62) follow by moving each three-bit block together.

**Remaining external dependency.** The [Base fields](lean/TetraStereo/Combinatorics/SeedBase.lean) include a rational rank table, an equivariant flag interpretation, a fixed three-bit symmetry, exact disjoint matrix products, addition of independent pairs and the one-bit laws and moments. The action equation applies to all formal coefficient functions. The independent addition laws use the support certificate named On. The [written source argument](../coherent-uniform/Consistency.md) points to a [represented model](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/StepRankIntegrals/RepresentedGaussianModel.lean#L15-L27). No theorem in this package constructs Base from that object. We did not build the upstream project. The [combined theorem](lean/TetraStereo/Combinatorics/GridMetricGenerated.lean#L53) still takes Base as an input.

## A finite formula for a path

Start with N equally likely outcomes and let the observation lose distinctions over time. For each outcome a, count how many outcomes are indistinguishable from it. Let t(a,k) be the last time this number is at most k. For each a and each k from 1 to N−1, add the following contribution to the variance in bits.

```
log₂((k + 1) / k) × t(a,k)² / N
```

For two outcomes that merge just after time t, both contributions are t²/2, giving t². The [exact formula](lean/TetraStereo/Combinatorics/AlphabetPlacementVariance.lean#L54) allows several merges at one time. Every pair loss occurs among the [recorded times](lean/TetraStereo/Combinatorics/AlphabetPlacementClock.lean), so the energy vanishes precisely when all pair losses occur at zero.

The [placement construction](lean/TetraStereo/Combinatorics/AlphabetPlacementCoherence.lean#L132) moves finite layouts simultaneously and preserves spectator information. Under the [chain reading assumptions](lean/TetraStereo/Combinatorics/AlphabetPlacementReading.lean#L25) and the stated coding bound, [transfer](lean/TetraStereo/Combinatorics/AlphabetPlacementTransfer.lean#L78) controls every threshold by a constant times 2^(−k/6) at block size 2^k. The constant may depend on the path. Constructing compatible readings for unequal cells, identifying their limits and verifying all path axioms remain open here. The Gaussian theorem applies directly to finite generated expressions. It does not assert that every path already has that representation.

## Verification

The [archive](reproduction.zip) contains three sibling directories. With a prepared Stereolib checkout matching the pinned Lean 4.28 toolchain, Mathlib revision, helper and manifest, run these commands from the extraction root.

```sh
cd harmonic-witnesses
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

The first script invocation checks plans only. The second checks the plans, then builds and kernel-replays each named target individually, using a shared lock and a systemd user scope with a 4 GiB aggregate cap and swap disabled. Set REPLAY_TMPDIR to choose the scratch directory. A prepared dependency cache can be supplied via LEAN_PACKAGE_CACHE.

The 30 seed, 24 metric and 21 alphabet modules produced [266 axiom reports](evidence/kernel.log). With the [74 base modules](../rank-realization/evidence/kernel.log) and [13 signed-selection modules](../signed-selection/evidence/kernel.log), the package contains 162 modules and 623 printed reports. The reports use at most propext, Classical.choice and Quot.sound. The largest recorded peak for this supplement was 658,718,720 bytes, with zero swap. The logs record focused checks in a shared isolated project. The archive contains the replayed sources and text evidence, without compiled dependencies.
