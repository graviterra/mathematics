# Graviterra Mathematics

Graviterra studies extremal problems in lattice geometry and how measurements reveal hidden structure in finite systems, molecular rings and quantum states.

[**Results by subject**](#theorems-and-proofs-by-subject) · [**Papers**](preprints/) · [**Lean proofs**](formalizations/THEOREMS.md) · [**Reproduction guides**](verification/) · [Cite this work](CITATION.md) · [Edition history](HISTORY.md)

<!-- Keep three examples here. Add new work by subject in preprints/README.md, with the claim, assumptions, evidence and dated package. Record releases in HISTORY.md and update verification/SHA256SUMS. Preserve existing anchors when changing the selection. -->

## Research highlights

<a name="finite-geometry"></a>

### How large can a maximal hollow lattice polytope be?

A lattice polytope is hollow when its interior contains no lattice point. In dimension four, a simplex with axis intercepts 2, 3, 7 and 42 has the largest volume among maximal hollow lattice polytopes. Its normalized volume is **1,764**. The paper determines the maximum in every positive dimension and proves that in each dimension the maximizing simplex is unique up to affine lattice equivalence.

[Averkov’s Conjecture 8](preprints/averkov/2026-12-20/) · [Hexagon 2612.05094](https://hexagonmath.org/2612.05094) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000095&version=1) · [Paper](preprints/averkov/2026-12-20/Averkov.pdf) · [Lean theorem](preprints/averkov/2026-12-20/lean/TetraStereo/HollowLiteral.lean#L99) · [Kernel replay](preprints/averkov/2026-12-20/lean/verification/)

### Can return counts reveal an entire system?

Two systems of reversible moves can agree on the number of returns for every individual walk. Count the starting states from which **all walks in a list return**. For *n* ≤ 8,597 states, the counts for every list of up to five walks, each shorter than 2*n*², determine the system up to a single relabelling.

[Paper](preprints/reversible-reconstruction/2026-12-18/reversible-reconstruction.pdf) · [Hexagon 2612.04501](https://hexagonmath.org/2612.04501) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000304&version=1) · [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-19-000304-v1%2Ff506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e) · [Seven-state example](preprints/reversible-reconstruction/2026-12-16/#8-when-a-single-walk-suffices-and-when-it-fails) · [Lean theorem](preprints/reversible-reconstruction/2026-12-16/lean/TetraStereo/Combinatorics/UniversalMolPortDoubling.lean#L21) · [Proof and replay](preprints/reversible-reconstruction/2026-12-18/#formal-verification)

<a name="how-many-states-can-give-exactly-the-same-spin-readings"></a>

### One Pauli pattern reveals what two axes hide

On a 50-site honeycomb patch, **128 mutually orthogonal states** give identical probabilities for every choice of X or Z at each site. For one fixed pattern of X, Y and Z, the joint probabilities determine every density matrix supported on the span of the matching singlets. Estimating those probabilities takes repeated measurements.

[Paper](preprints/clar-readout/2026-12-18/manuscript.pdf) · [Interactive experiment](https://www.graviterra.org/clar-number) · [Lean theorem](preprints/clar-readout/2026-12-18/lean/TetraStereo/Combinatorics/UniversalMolClarXYZTomography.lean#L22) · [Scope and verification](preprints/clar-readout/2026-12-18/verification.md)

## Theorems and proofs by subject

| Subject | Explore |
|---|---|
| <a name="arithmetic-and-lattices"></a><a name="one-count-determines-an-infinite-sequence"></a><a name="an-explicit-cutoff-for-zakharovs-conjecture-in-dimension-five"></a>[Lattices and zero sums](preprints/#lattices-and-zero-sums) | [Averkov’s volume bound](preprints/averkov/2026-12-20/) · [Zakharov’s prime cutoff in dimension five](preprints/zakharov/threshold-2026-12-16/) · [Vertex bounds](preprints/zakharov/endpoint-2026-12-16/) · [Empty simplices](preprints/empty-simplices/2026-12-15/) |
| <a name="measurement-and-reconstruction"></a><a name="how-many-sites-determine-a-ring"></a><a name="when-every-tick-tells-the-same-story--16-december-2026"></a><a name="what-survives-29-flips--16-december-2026"></a>[Reconstruction](preprints/#reconstruction) | [Six papers on independent composition](preprints/reconstruction/2026-12-22/) · [Prime rings in twelve offsets](preprints/ring-order/2026-12-21/) · [Shorter tests in Lean](preprints/ring-order/2026-12-21/COVERAGE.md) · [Binary rings](preprints/ring-order/2026-12-16/) · [Pooled counts](preprints/ring-observations/2026-12-16/) · [Damaged rings](preprints/ring-witnesses/2026-12-16/) |
| [Mechanical refocusing](preprints/mechanical-refocusing/2026-12-22/) | [Mechanical refocusing and the forces a ring can hide](https://hexagonmath.org/2612.06111v1) · [Palomar v1 · Theorem E5a, graph rank](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000176&version=1) · [Lean proof](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/TetraStereo/Rank.lean#L24) |
| [Split Langevin dynamics](preprints/split-langevin/2026-12-22/) | [Launch information](preprints/split-langevin/2026-12-22/revision-2/launch-transition.pdf) · [Brownian switching](preprints/split-langevin/2026-12-22/revision-2/brownian-switching.pdf) · [Proof supplement](preprints/split-langevin/2026-12-22/switch-proofs.pdf) · [Lean coverage](preprints/split-langevin/2026-12-22/revision-2/claims.md) · [Palomar · switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) · [Palomar · prediction](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) · [Palomar · exact launch](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1) · [Palomar · two scales](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) |
| <a name="what-can-two-readings-tell-us-about-a-third"></a>[Gaussian filtrations](preprints/gaussian-flags/) | [One geometry for overlapping observations](preprints/gaussian-flags/product-paths/) · [What survives four copies?](preprints/gaussian-flags/replication/) · [Equal groups on every finite alphabet](preprints/gaussian-flags/finite-paths/) · [Different maps, one Gaussian reading](preprints/gaussian-flags/bit-stability/) · [A coin and a three-position dial](preprints/gaussian-flags/alphabet-routes/) · [A continuum of Gaussian readings](preprints/gaussian-flags/rank-limits/) · [Equal-cell paths and exact independence at the limit](preprints/gaussian-flags/uniform-paths/) · [Gaussian pairs of compound readings](preprints/gaussian-flags/harmonic-witnesses/) · [All primitive signed pairs](preprints/gaussian-flags/signed-selection/) · [From finite tests to Gaussian pairs](preprints/gaussian-flags/rank-realization/) · [One gate and two median readings](preprints/gaussian-flags/coherent-uniform/) · [Automatic median overlap](preprints/gaussian-flags/automatic-median/) · [Seven line errors](preprints/gaussian-flags/conditional-grid/) · [Two score levels force ½](preprints/gaussian-flags/optimal-gap/) · [Approaching ½ with exact independence](preprints/gaussian-flags/optimal-gap/RARE.md) · [Any number of levels](preprints/gaussian-flags/optimal-gap/TILT.md) · [What a sum must hide](preprints/gaussian-flags/four-frames/) · [29 cycles, one equation](preprints/gaussian-flags/one-octagon/) · [Sharp 1/2 for a restricted family](preprints/gaussian-flags/four-frames/FOUR.md) · [Seven readings](preprints/gaussian-flags/seven-closure/) · [Independence](preprints/gaussian-flags/rational-approximation/) |
| <a name="permutation-cycles-and-ground-state-symmetry-at-a-return-in-total-spin"></a><a name="when-the-singlet-returns-in-a-six-spin-magnet"></a><a name="four-loops-and-the-energy-variance-of-a-six-spin-singlet"></a><a name="what-is-real-about-resonance"></a>[Spin and resonance](preprints/#spin-and-resonance) | [Two rounds versus three](preprints/quantum-rounds/2026-12-19/) ([Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000096&version=1)) · [Lattice quotients and spin symmetry · v2](preprints/spin-return/2026-12-18-v2/manuscript.pdf) · [Eight-site rings](https://www.graviterra.org/spin-return) · [Singlet return](https://www.graviterra.org/v6-reentry) · [Variance](https://www.graviterra.org/v6-variance) · [Benzene](preprints/resonance/2026-12-17/) |
| <a name="ring-geometry-and-shared-constraints"></a><a name="can-one-number-identify-a-ring"></a><a name="how-much-depth-can-a-drawing-hide"></a><a name="three-bridges-agree-in-pairs"></a>[Ring geometry](preprints/#ring-geometry-and-motion) | [Symmetry and hydroquinone](preprints/ring-branching/2026-12-19/) · [Four marks](https://www.graviterra.org/discoveries#four-marks) · [Four-cycle](preprints/ring-readings/2026-12-16/) · [Three bridges](families/002/) |
| <a name="motion-and-configuration-spaces"></a><a name="two-chords-reveal-a-difference-that-every-three-note-test-misses"></a>[Motion and shape](CONTENTS.md#what-counts-as-a-different-configuration) | [Molecular records](FINDINGS.md) · [Ring decoder](https://www.graviterra.org/stereolib#sl-counts) · [Musical examples](experiments/) |
| <a name="new-proofs--15-december-2026"></a><a name="what-measurements-can-miss"></a>[Constraints and uncertainty](preprints/#constraints-and-uncertainty) | [Orientation tests](preprints/closed-search/2026-12-15/) · [Triene circuits](https://www.graviterra.org/findings#circuits) |
| <a name="seven-mixed-readings-isolate-a-prime"></a><a name="what-must-come-from-the-same-prime"></a>[Arithmetic](CONTENTS.md#what-does-arithmetic-reveal) | [Illustrated guide](ARITHMETIC.pdf) · [Notes](preprints/arithmetic/notes/NOTE_INDEX.md) |

## Reading and reproducing the studies

The [20 family guides](CONTENTS.md) distinguish written arguments, finite calculations and formal proofs. Check the hypotheses of each Lean declaration and the scope of its [replay record](verification/). Experimental validation and independent review require separate evidence.

**Data and indexes** · [Guide for AI agents](catalogue/llms.txt) · [File inventory and SHA-256 hashes](verification/SHA256SUMS) · [277 entries and evidence types](catalogue/questions.csv) · [91 archived papers](preprints/library.csv) · [Original Lean register](formalizations/manifest.json)

M. Reale, Ph.D., directed this research at Graviterra in collaboration with ChatGPT Astra. [Methods and credits](METHODOLOGY.md) · [Original writing and figures · CC BY 4.0](LICENSE) · [Software · Apache 2.0](formalizations/lean/LICENSE) · [Scope and exceptions](CITATION.md#licenses-by-material)
