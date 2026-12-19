# Recovering ring symmetry from the branching of distance measurements

**Michael J Reale, Ph.D.** (Graviterra) and **ChatGPT Astra**

[When the observation keeps a lost geometric symmetry, with a sharp hydroquinone error bound](survival.md)

[Hydroquinone, isotope labels and the two-conformer test](hydroquinone.md) · [Explore the molecule](hydroquinone.html) · [Rotate the earlier eight-site witness](eight-witness.html)

[Arbitrary fused and bridged networks, two-shape reconstruction and the exact distance to closure](network.md)

[Companion note on exact bond lengths, optimal samples and the four-site obstruction](fixed-length.md)

[Manuscript source](manuscript.tex) · [Reconstruction proofs and examples](reconstruction.tex) · [Prior work](precedent.tex) · [Bibliography](references.bib) · [Earlier counting results](../spin-symmetry-return/ring-boundary.md)

## What information identifies the group?

Take a known placement of at least three distinct sites in Euclidean three-space. The unknown marking consists of site colours and ordered pair colours, which can encode absent edges. A faithful reading identifies two squared-distance tables exactly when one is a relabelling of the other preserving that marking. The observer can compare readings and address sites. The decoder receives neither the marking nor its automorphism group.

For each ordered pair of different sites, move the first away from the second by a fraction `t` of their separation and the second away by twice that amount. Use the same sufficiently small positive `t` throughout. Assign identical symbols to coincident readings. The permutations preserving the resulting off-diagonal matrix are **exactly** the marking-preserving permutations induced by Euclidean isometries at the original placement. Both orientations of space are allowed. The cost of acquiring the matrix is `n(n−1)` readings. The reference decoder enumerates permutations.

For a different source of data, one can recover an abstract group on anonymous copies of a nearby asymmetric table. This requires a complete set of copies inside the specified neighbourhood and records that retain how site rows correspond across two copies. Choosing one copy as identity recovers multiplication.

Counting alone loses information. In a family of one-site radial motions, two marked tetrahedral four-cycles have identical sets of labelled copies and nonisomorphic groups of order four. A second comparison uses only undirected markings and hides even the group order. The joint probes distinguish them. The examples are mathematical frameworks. The open placement assumption may fail for a rigid molecule. Exact equality of faithful readings is an assumption about the measurement, with a polynomial construction in the paper. No robustness, energy or experimental accessibility result is claimed.

## Lean entry points

All entries below are in `TetraStereo/Combinatorics/`.

| Question | Source and result |
| --- | --- |
| What does the local count measure? | [Law](../../../TetraStereo/Combinatorics/UniversalRingBoundaryLaw.lean) and [Index](../../../TetraStereo/Combinatorics/UniversalRingBoundaryIndex.lean) |
| What is sufficient to calibrate the experiment? | [Cell](../../../TetraStereo/Combinatorics/UniversalRingReconstructionCell.lean) and [Scale](../../../TetraStereo/Combinatorics/UniversalRingReconstructionScale.lean), `calibrated_iff` and `pair_scale_orbit` |
| Why is the recovered group unique? | [Decoder](../../../TetraStereo/Combinatorics/UniversalRingReconstructionDecoder.lean), `experiment`, `scan_spatial` and `germ_unique` |
| Can we replay the four-site matrices? | [Replay](../../../TetraStereo/Combinatorics/UniversalRingReconstructionReplay.lean), `replay` and the two executable guards |
| Why can one-site data fail? | [Unary](../../../TetraStereo/Combinatorics/UniversalRingReconstructionUnary.lean) and [Undirected](../../../TetraStereo/Combinatorics/UniversalRingReconstructionUndirected.lean) |
| Can we forget site names? | [Records](../../../TetraStereo/Combinatorics/UniversalRingReconstructionRecords.lean) and [Profile](../../../TetraStereo/Combinatorics/UniversalRingReconstructionProfile.lean), `profile_reconstruction` |

See [the bounded build instructions](../../BUILDING.md) before running any builds. The formal results appendix lists the companion modules for the earlier geometric, harmonic and decision results.

To typeset the paper from this directory, run `tectonic manuscript.tex` with the three TeX files and bibliography together.
