# When do finite rank tests force a Gaussian pair?

**Graviterra · Research with ChatGPT Astra · 20 December 2026**

Imagine recording only whether each of two scores clears a threshold. Each question gives a yes or no. At rational thresholds we know the mass of each yes, and a rank table gives the mass of two yeses together. Can those numbers describe a real pair of scores? What forces their joint law to be Gaussian?

**Lean constructs the joint law.** It starts with two one-dimensional probability distributions and a compatible rank geometry. The joint law is constructed without supplying a correlation. For two copies with the same rational intersection ranks, exact disjoint products and the specified finite mesh bounds, Lean proves exact normalized replication. With finite second moments the pair is Gaussian. This includes singular pairs.

[Main theorem](lean/TetraStereo/Combinatorics/PairProgram.lean) · [Joint law](lean/TetraStereo/Combinatorics/JointCuts.lean) · [Kernel record](evidence/kernel.log) · [Reproduction archive](reproduction.zip) · [Full construction and its external input](https://github.com/graviterra/mathematics/tree/1dcb8ca4f724509239e85449fd0753b362dc36c8/preprints/gaussian-flags/coherent-uniform)

## What the combined theorem requires

Give each finite rational expression a number between zero and its arity. The tests include the rank equations, universally valid inclusions, selected product identities and simultaneous renamings. Each listed two-copy experiment adds nested cuts, prescribed marginal tails, equal pair ranks across copies, exact products for expressions in separate copies and the two-copy mesh comparisons. [The compiler](lean/TetraStereo/Combinatorics/PairProgram.lean) specifies these tests.

**The remaining input is approximate finite feasibility.** For each positive integer n, one bounded numerical assignment must meet the first n polynomial inequalities with additive error at most 1/(n+1). Different n may use completely different assignments. The tolerance applies to the polynomial inequalities after clearing denominators. No convergence of those assignments is required.

[PairTests.build](lean/TetraStereo/Combinatorics/PairProgram.lean#L88) yields one table with exact specified products and renamings. It gives a Gaussian law for each listed experiment with probability marginals of finite second moment. The table is shared. Different pairs can have different classical probability spaces. Arbitrary families of experiments contribute only countably many distinct polynomial inequalities.

[PairTests.finiteObstruction](lean/TetraStereo/Combinatorics/PairProgram.lean#L103) gives a one-way test for failure. If no table satisfies the stated conclusion, a finite list of requirements defeats every bounded assignment by a positive margin. In the reverse direction a failed mesh test alone says less. The conclusion does not require all the mesh inequalities.

The numerical tests can be evaluated on finite boxes. The enumeration in this existence theorem uses classical choice, and marginal probabilities enter through integer bounds. The theorem supplies no algorithm for deciding feasibility or predicting when a digit stabilizes.

## How the proof works

1. **Select the ranks.** [BoxTree](lean/TetraStereo/Combinatorics/BoxTree.lean) interleaves digits by increasing term-plus-digit index, then term. [BoxClosed](lean/TetraStereo/Combinatorics/BoxClosed.lean) turns vanishing prefix errors into exact feasibility. [BoxTerms](lean/TetraStereo/Combinatorics/BoxTerms.lean) constructs the rank rules. [TermDecision](lean/TetraStereo/Combinatorics/TermDecision.lean) decides universal inclusion with decidable label equality. A failed check produces a rational counterexample.
2. **Build the geometry.** [TermTable](lean/TetraStereo/Combinatorics/TermTable.lean) provides a raw interpretation with zero bottom ranks. [StrictRanks](lean/TetraStereo/Combinatorics/StrictRanks.lean) makes inclusion equivalent to zero directed rank loss. Each new round supplies witnesses for sums and matrix images, even for inputs built from previous witnesses. [RankGeometry](lean/TetraStereo/Combinatorics/RankGeometry.lean) constructs a complete distinguished family of actual rational subspaces. Its arbitrary joins and meets are relative to that family. [RankBoxes](lean/TetraStereo/Combinatorics/RankBoxes.lean) preserves exact stagewise matrix products. [RankAction](lean/TetraStereo/Combinatorics/RankAction.lean) lifts rank-preserving permutations, and [TermContinuity](lean/TetraStereo/Combinatorics/TermContinuity.lean) proves density of finite terms and bounds the error of each expression.
3. **Construct the measure.** For a finite grid, take successive differences between two nested ranks. Modularity keeps each strip mass decreasing as the other threshold rises. [CutGrid](lean/TetraStereo/Combinatorics/CutGrid.lean) fits every finite grid. [CutCompact](lean/TetraStereo/Combinatorics/CutCompact.lean) takes one measure on pairs of rational lower sets satisfying all grids. The marginal equations give full mass to cuts of real numbers with their correct endpoints. [CutDecode](lean/TetraStereo/Combinatorics/CutDecode.lean) and [RealCharts](lean/TetraStereo/Combinatorics/RealCharts.lean) preserve threshold atoms.
4. **Prove Gaussianity.** [TermMesh](lean/TetraStereo/Combinatorics/TermMesh.lean) implements the square-root threshold comparison in rational arithmetic for either sign. [ReplicationFinite](lean/TetraStereo/Combinatorics/ReplicationFinite.lean) derives exact two-copy replication. [ReplicationLaw](lean/TetraStereo/Combinatorics/ReplicationLaw.lean) iterates the characteristic-function identity. [MarginalGaussian](lean/TetraStereo/Combinatorics/MarginalGaussian.lean) and [PairTests](lean/TetraStereo/Combinatorics/PairTests.lean) connect this argument to the selected ranks.

## How fast may the number of copies grow?

An independent result in the package answers a question about the coefficient comparison in the [consistency argument](https://github.com/graviterra/mathematics/blob/1dcb8ca4f724509239e85449fd0753b362dc36c8/preprints/gaussian-flags/coherent-uniform/Consistency.md). Use the first m harmonic weights, normalized so their squares sum to one. Compare these weights, padded with zeros, to the list in which each weight is repeated q times and divided by the square root of q. Write H for the harmonic numbers and D for the squared distance of those lists in the specified order.

[HarmonicCopy.upper and lower](lean/TetraStereo/Combinatorics/HarmonicCopy.lean#L231) give

$$
0 \leq \frac{2H_{\min(q,m)}}{H_m} - D(m,q) \leq \frac{4}{H_m}.
$$

For a positive integer copy count q depending on m, **the squared error tends to zero exactly when the ratio of harmonic numbers H(q)/H(m) tends to zero**. Every fixed q works. Setting q equal to m gives limiting squared error **two**. This boundary concerns the specified coefficient comparison. Other couplings could have different costs.

[HarmonicRows](lean/TetraStereo/Combinatorics/HarmonicRows.lean) proves a central limit result for the weighted sums. [HarmonicCoupling](lean/TetraStereo/Combinatorics/HarmonicCoupling.lean) constructs source and replica on the same independent slots and computes their exact mean squared difference. [HarmonicTerms](lean/TetraStereo/Combinatorics/HarmonicTerms.lean) transfers convergence to every fixed finite term, with a fixed positive copy count per mark, given the two marginal and one intersection rank identities for each mark at every stage. Different marks can have different centered unit-variance input laws. The two scores being compared share slots.

## What remains in the full construction

The finite program theorem covers the specified pair experiments. The [coherent uniform model](https://github.com/graviterra/mathematics/tree/1dcb8ca4f724509239e85449fd0753b362dc36c8/preprints/gaussian-flags/coherent-uniform) also requires consistent choices across all signed paths. These steps still need formal integration.

* **Feasibility.** Instantiate the signed labels, allowed relabelings and disjoint matrix products on common supports. Connect the external represented seed to the three rank identities in `Harmonic.Compare` simultaneously. Show that the two controlled-flip **intersection** ranks satisfy the inequalities, and handle replication for variable block sizes. The mass of one three-copy median alone cannot do this. The external project was not rebuilt here.
* **Metric structure.** Supply the chart laws, angle formula, midpoint and scaling hypotheses of [CubeChart](lean/TetraStereo/Combinatorics/CubeChart.lean) and [CubeChartAction](lean/TetraStereo/Combinatorics/CubeChartAction.lean) from the same selected geometry. [CubeSymmetry](lean/TetraStereo/Combinatorics/CubeSymmetry.lean) and [CubeChartPaths](lean/TetraStereo/Combinatorics/CubeChartPaths.lean) prove symmetry and path consequences with those inputs.
* **All alphabets.** [AlphabetProfile](lean/TetraStereo/Combinatorics/AlphabetProfile.lean), [AlphabetFlag](lean/TetraStereo/Combinatorics/AlphabetFlag.lean) and [AlphabetCut](lean/TetraStereo/Combinatorics/AlphabetCut.lean) check coding and error estimates. Construct the common compatible placements of the actual flags and verify the remaining contraction, density and limit hypotheses for every finite diagram.

There is no end-to-end kernel proof here of all the path laws, exact independence and generation for the intended uniform model.

## Replay

The archive contains 74 modules, including the four earlier modules, and the pinned project files. After extracting into an empty directory, use a prepared [Stereolib checkout](https://github.com/graviterra/stereolib-lean) with Lean 4.28.0 and Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The helper digest and dependency manifest must match. All direct imports must already be built. On this machine the Gaussian imports required a second prepared cache at the same Mathlib revision. Set `LEAN_PACKAGE_CACHE` to the corresponding directory of Lake packages if needed.

```sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
```

The first replay command inspects exact plans. The second checks again, builds one named dependency closure at a time under a 4 GiB systemd limit with swap disabled, then calls `leanchecker` for each named module. It requires user scopes and cgroup v2. The [record](evidence/kernel.log) extracts each target's own axiom reports, kernel replay line and scope counters. The development replay ran in batches in one isolated project as the modules were completed. The final sources were compared byte for byte with that project. All 74 replays passed. The largest recorded peak was 655,794,176 bytes, with zero swap. All 303 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`.
