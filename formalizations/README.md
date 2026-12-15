# What has a Lean statement?

[Family guides](../CONTENTS.md) · [Machine-readable register](manifest.json) · [All assertions at both entry points](endpoints.csv) · [How to check](../verification/)

Each entry identifies the scope of the selected declarations. The register uses the original qualified names. The links point to either the exact Stereolib snapshot or a local source copy. A theorem about an input model leaves open the choice of that model. An empty list means no declaration is offered here for the principal claim.

## Two recorded proof runs

| Entry point | Project modules selected | Axiom checks at entry | Original run |
|---|---:|---:|---|
| [HexagonCageResults](lean/TetraStereo/Combinatorics/HexagonCageResults.lean) | 98 | 38 | [Plan](../verification/records/cages.plan) · [Log](../verification/records/cages.log) |
| [UniversalResults](lean/TetraStereo/Combinatorics/UniversalResults.lean) | 134 | 50 | [Plan](../verification/records/geometry.plan) · [Log](../verification/records/geometry.log) |

The entries count checks at these two files. The modules overlap. The build logs show cache reuse and local dependency changes. The assertion command checks the transitive axioms against the [project allowlist](lean/TetraStereo/KernelOnly.lean). These records do not certify a fresh rebuild or peer review.

## Selected statements by family

### [001 · Empty lattice simplices and the logarithmic cyclicity deficit](../families/001/README.md)

Supporting residue lemmas. The logarithmic bound and simplex lifting argument are written.

[Companion reading](../preprints/reslift/)

- ContactResidueDescent · [`descent`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactResidueDescent.lean#L25) · [`representative_law`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactResidueDescent.lean#L45) · [`diagonal_iff`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactResidueDescent.lean#L63) · [`box_closed`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactResidueDescent.lean#L95)

### [002 · Simultaneous closure of molecular rings](../families/002/README.md)

Exact signed-step answers on eight sites and the independent-error threshold. Input steps are prescribed. The general graph classification is written.

[Companion reading](../preprints/overlap/)

- UniversalWordLaw · [`word_law`](lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L64) · [`forced_last`](lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L70)
- UniversalShoulders · [`allE_iff`](lean/TetraStereo/Combinatorics/UniversalShoulders.lean#L38) · [`threshold`](lean/TetraStereo/Combinatorics/UniversalShoulders.lean#L63)

### [003 · Straight-edge motion of spatial graphs](../families/003/README.md)

The six-vertex classification uses a written proof and a finite comparison. No Lean certificate for that classification is claimed.

### [004 · Binary coverage and integer lattice obstructions](../families/004/README.md)

Supporting additive lemmas. The extremal rank gap and its realization in the stated family use written arguments.

[Companion reading](../preprints/seam/)

- ContactFactorSeam · [`collision`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L28) · [`injective_iff_pairs`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L34) · [`injective_iff`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L46) · [`bijective_iff`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L65) · [`replace_right`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L86) · [`all_fibers`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L102) · [`constant_sizes`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ContactFactorSeam.lean#L123)

### [005 · The distinguished parity obstruction](../families/005/README.md)

The obstruction and the tree construction use written arguments and computational examples.

[Companion reading](../preprints/join/)

### [006 · Configuration spaces and stereochemical completeness](../families/006/README.md)

Connected components given an appropriate decomposition, plus relabeling under local path connectedness. Computing a general decomposition is separate.

- ConfigurationSpaceCells · [`component_iff_reach`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ConfigurationSpaceCells.lean#L86) · [`motion_mod_relabelling_iff`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ConfigurationSpaceCells.lean#L112)

### [007 · Information loss in molecular representations](../families/007/README.md)

Forty configurations and two disjoint sets of twenty. Import and conversion behavior is an experiment on specified software.

- AlkeneNetworkSwitching · [`theta_configurations`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/AlkeneNetworkSwitching.lean#L140) · [`partial_observations_partition_cage`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/validation/ring-chronology/AlkeneNetworkSwitching.lean#L153)

### [008 · Musical ambiguity and multiscale reconstruction](../families/008/README.md)

Finite musical census and written molecular construction. No Lean coverage claimed for the music result.

[Companion reading](../preprints/fiber/)

### [009 · Fixed-length polygons and admissible bend patterns](../families/009/README.md)

Mirror avoidance assumes the specified equivariant chart. Realizing bends with prescribed lengths is a separate written argument.

[Companion reading](../preprints/puckering/)

- MirrorMotionChart · [`chart_joined_mirror_iff`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/MirrorMotionChart.lean#L107)

### [010 · Geometric constraints invisible to local measurements](../families/010/README.md)

Ideal straight unit bonds, exact tetrahedral geometry, indexed turns. Cover-based counting assumes a covering component.

[Companion reading](../preprints/cages/2026-12-15/)

- HexagonStripThreshold · [`five_impossible`](lean/TetraStereo/Combinatorics/HexagonStripThreshold.lean#L47) · [`five_releases`](lean/TetraStereo/Combinatorics/HexagonStripThreshold.lean#L119) · [`release_threshold`](lean/TetraStereo/Combinatorics/HexagonStripThreshold.lean#L90)
- HexagonEmbedded · [`unbounded_embedded`](lean/TetraStereo/Combinatorics/HexagonEmbedded.lean#L24)
- HexagonClearance · [`floor_iff`](lean/TetraStereo/Combinatorics/HexagonClearance.lean#L56) · [`floor_eight`](lean/TetraStereo/Combinatorics/HexagonClearance.lean#L86) · [`below_floor`](lean/TetraStereo/Combinatorics/HexagonClearance.lean#L92)
- HexagonOrbit · [`eighty_eight`](lean/TetraStereo/Combinatorics/HexagonOrbit.lean#L98) · [`release_counts`](lean/TetraStereo/Combinatorics/HexagonOrbit.lean#L103)
- HexagonCageCount · [`inventory_count`](lean/TetraStereo/Combinatorics/HexagonCageCount.lean#L112)
- HexagonCageComponent · [`run_component`](lean/TetraStereo/Combinatorics/HexagonCageComponent.lean#L51)

### [011 · One geometry for every ring](../families/011/README.md)

Rational polynomial constraints over the reals, with full input lists where required. The fourteen-site gap and inversion use the narrower diamond walk model.

[Companion reading](../preprints/geometry/)

- UniversalDecide · [`decideSat_iff`](lean/TetraStereo/Combinatorics/UniversalDecide.lean#L86)
- UniversalJoin · [`decideJoin_iff`](lean/TetraStereo/Combinatorics/UniversalJoin.lean#L351)
- UniversalResults · [`graph_decision`](lean/TetraStereo/Combinatorics/UniversalResults.lean#L30)
- UniversalStereoDecide · [`solve_iff`](lean/TetraStereo/Combinatorics/UniversalStereoDecide.lean#L22)
- UniversalQuantified · [`robust_run_iff`](lean/TetraStereo/Combinatorics/UniversalQuantified.lean#L247) · [`fixed_run_iff`](lean/TetraStereo/Combinatorics/UniversalQuantified.lean#L252)
- UniversalIdentifiability · [`identifiable_iff`](lean/TetraStereo/Combinatorics/UniversalIdentifiability.lean#L74) · [`disagreement_iff`](lean/TetraStereo/Combinatorics/UniversalIdentifiability.lean#L60)
- UniversalDiamond · [`next_after_six`](lean/TetraStereo/Combinatorics/UniversalDiamond.lean#L110)
- UniversalNoCoverGaps · [`ring14_minima`](lean/TetraStereo/Combinatorics/UniversalNoCoverGaps.lean#L35)
- UniversalSymmetry · [`Walk.completed_symmetry`](lean/TetraStereo/Combinatorics/UniversalSymmetry.lean#L128)
