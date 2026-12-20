# A continuum of Gaussian readings from countably many bits

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

Give every finite binary prefix a different bit position. At step three, the strings **0100…** and **0101…** use the same position. At step four they use different positions. They stay separate forever. At the next step both move again.

**Every reading moves by distance √2 at every step. Every distinct pair eventually stays exactly √2 apart.** Lean verifies a single complete geometry in which those distances hold simultaneously for every infinite binary string. Each reading has a standard normal law. The proof starts from a [signed rank table satisfying Output](../signed-selection/lean/TetraStereo/Combinatorics/SignedSelection.lean#L80).

[Stream construction](lean/TetraStereo/Combinatorics/PassageStreams.lean#L26) · [Standard normal laws](lean/TetraStereo/Combinatorics/PassageContinuum.lean#L67) · [Independence after closure](lean/TetraStereo/Combinatorics/PassageSeparate.lean#L60) · [246-module reproduction package](reproduction.zip)

## What survives an arbitrary split?

Color each stream red or blue by **any** rule. Try a particularly difficult one. A stream is red if it eventually stays zero and blue otherwise. Every finite prefix occurs in both colors. No single stage can tell all red streams from all blue ones.

On each side, form finite expressions from the readings using nonnegative scaling and sums with specified parentheses. Include their metric limits. At any real threshold a reading gives a subspace, called its cut. Combine cuts on each side by intersections, sums of subspaces, images and inverse images under rational matrices.

The [matrix product theorem](lean/TetraStereo/Combinatorics/PassageSeparate.lean#L60) gives an exact answer for the space of matrices whose columns satisfy the first construction and whose rows satisfy the second. **Its rank is the product of their ranks.** This holds for every finite test, with the same assignment of streams to readings for every coloring. The theorem allows any coloring into the natural numbers and disjoint finite sets of colors.

The proof separates just the streams used in a [finite calculation](lean/TetraStereo/Combinatorics/ColorForm.lean). A test involving limits needs at most [countably many approximants](lean/TetraStereo/Combinatorics/PassageLeaves.lean). An increasing sequence of finite requirements selects [one pair of moving blocks](lean/TetraStereo/Combinatorics/PassageCountable.lean) for that test. The [closedness argument](lean/TetraStereo/Combinatorics/PassageLocal.lean) then supplies exact representatives on those blocks. The two blocks can depend on the test.

## The general theorem

Fix a signed table and take the [metric closure of its generated readings](../uniform-paths/). A sample is a sequence in this space whose distance to zero is bounded on a set of stages selected by a common nonprincipal ultrafilter. Each sample can have its own bound.

| Result | Scope |
|---|---|
| [One simultaneous rank table](lean/TetraStereo/Combinatorics/PassageTable.lean) | Every finite rational term has a selected limiting rank. Ordinary limits are respected whenever they exist. |
| [Complete metric image](lean/TetraStereo/Combinatorics/PassageClosed.lean#L21) | Sequences represent [the same point](lean/TetraStereo/Combinatorics/PassageAll.lean#L55) exactly when their distance tends to zero along the filter. The resulting metric ultrapower is realized by flags in one rank geometry. Completeness concerns the image. |
| [All finite expressions](lean/TetraStereo/Combinatorics/PassageBounded.lean) | For any two expressions built with zero, inputs, nonnegative scaling and binary metric sums, the distance in the image equals the selected limit of the original distances. Every pair has a centered joint Gaussian law. |
| [Relabelings](lean/TetraStereo/Combinatorics/MoveLocal.lean) | A permutation approximable by a simultaneous symmetry on each finite family in the series induces an [exact action](lean/TetraStereo/Combinatorics/MoveAction.lean) on the limiting flags. Different finite families can use different symmetries. |
| [Changing binary paths](lean/TetraStereo/Combinatorics/PassageBits.lean) | The size of the cube, the bit positions and the entire equal-cell path can vary. A bound on the sum of squared loss times suffices. Comparable paths on common coordinates retain the sum-of-squares distance formula. |

A selected limit is a genuine choice. Pair one fixed standard reading alternately with itself and with a reading on an independent bit. The squared distance alternates between 0 and 2. The construction chooses one of those values consistently. For the stream example each fixed pair distance stabilizes in the ordinary sense. For general diagrams [alignment estimates](lean/TetraStereo/Combinatorics/AlignRanks.lean) can prove [ordinary convergence of matrix ranks](lean/TetraStereo/Combinatorics/AlignIdentification.lean#L97).

## Why the sum survives

A comparison of three readings might appear to require a common joint probability law. The proof uses only two-reading laws. It starts with [one-sided cut bounds](lean/TetraStereo/Combinatorics/PassageOrder.lean). Two readings of equal mean must agree if no pair of strictly separated rational thresholds can put the first above the second. A [join of finite tests](lean/TetraStereo/Combinatorics/PassageEnvelope.lean) transfers those bounds through the grid sum. The [identification theorem](lean/TetraStereo/Combinatorics/PassageIdentity.lean) requires vanishing squared error to the proposed output. The one-sided tracking condition on its own is weaker.

To compare two arbitrary expressions, the proof controls both their meet and their join. [Modularity](lean/TetraStereo/Combinatorics/PassageBound.lean) forces the joint ranks once the marginal ranks are known. There is a second conservation argument for the metric. The squares of the difference and of the sum add up to twice the total squared size. [Lower bounds on both expectations](lean/TetraStereo/Combinatorics/RectCost.lean) leave no room for either to lose mass. This gives [closure under sums](lean/TetraStereo/Combinatorics/PassageCone.lean) without a separate variance hypothesis at each intermediate node.

**The zero boundary matters.** A centered Gaussian of positive variance has half its mass at or above zero, however small that variance is. At zero variance the entire mass qualifies. We [normalize the radius](lean/TetraStereo/Combinatorics/PassageRadius.lean) and use the literal origin for a vanishing column. The metric conclusions apply to the original stage readings. The real-cut rank convergence statements concern the adjusted stages. We do not infer convergence of unadjusted median ranks from convergence in distance.

## What remains open

The [harmonic construction](../harmonic-witnesses/) still starts from a fixed geometry called Base. The [binary path representation](lean/TetraStereo/Combinatorics/FrameRealization.lean) recovers exactly the admissible paths on binary cubes. Constructing Base from the external represented model remains open in Lean.

The [finite-alphabet argument](../coherent-uniform/Alphabets.md) still needs compatible approximants for general unequal cells, including the common placements that implement the prescribed relabelings and replication. The results here supply a place to realize those approximants. The stream example establishes a rank product property. It supplies neither a common classical joint law for every reading nor an unconditional solution to the full path problem.

## Verification

[60 focused module replays](evidence/kernel.log) include 222 printed axiom reports using only propext, Classical.choice and Quot.sound. Peak memory across these checks was 624,050,176 bytes with zero swap. The [archive](reproduction.zip) contains the five source directories, 246 Lean modules and 955 cumulative axiom reports. It excludes compiled dependencies.

With the archive extracted and a Stereolib checkout containing the matching Lean 4.28 toolchain, Mathlib cache, build helper and manifest, run the following from the extraction directory. The first invocation checks the plans. The second builds and kernel-replays individual targets under a shared lock in a 4 GiB systemd scope with zero swap.

```sh
cd rank-limits
sha256sum --quiet -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

Set REPLAY_TMPDIR to choose the scratch directory and LEAN_PACKAGE_CACHE to select a prepared dependency cache.
