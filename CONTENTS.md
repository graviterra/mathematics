# Twenty questions from ring geometry to arithmetic

[Motion and shape](#how-can-a-ring-move-and-which-measurements-settle-its-shape) · [Feasibility](#which-arrangements-can-exist) · [Configurations](#what-counts-as-a-different-configuration) · [Arithmetic](#what-does-arithmetic-reveal) · [Related studies](#related-studies)

A family brings together arguments, examples and checks that address the same question. The numbering stays fixed across editions. The evidence in the last column applies only to the result named there.

[Families 001–011](OVERVIEW.pdf) · [Families 012–019](GEOMETRY.pdf) · [Family 020](ARITHMETIC.pdf) · [Papers and data](preprints/) · [Index by subject](catalogue/) · [Theorems by name](formalizations/THEOREMS.md) · [Proof register](formalizations/)

## How can a ring move, and which measurements settle its shape?

| Family | Central question | Evidence |
|---|---|---|
| [012 · Energy barriers](families/012/) | Is there a finite list of barrier heights for every pair of poses? | Lean dichotomy for a fixed polynomial model. The force-field comparison is numerical. [Dichotomy](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalCellLandscape.lean#L65) |
| [013 · One contact center](families/013/) | When can all distances from one site reach their maxima together? | Lean construction and path theorem allowing coincident sites and crossings. [Radial theorem](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalFlipRadial.lean#L77) |
| [014 · Remote constraints](families/014/) | Can a distant contact prevent a local reversal? | Lean threshold and component count for a shared triangular frame. [Classification](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalContactSafeReplay.lean#L79) |
| [015 · Shared orientations](families/015/) | When do five-site tests settle a global question? | Lean thresholds of six, eight and five under different shared data. [Sharp examples](formalizations/THEOREMS.md#family-015) |
| [016 · Three anchors](families/016/) | How many more distances determine the entire table? | Lean completion count and optimal fixed measurements. [Optimality](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPlaneAdaptive.lean#L80) |
| [017 · Joining frames](families/017/) | Can unique local assignments contradict one another? | Lean alignment theorem and eight-carbon example. The 72-window case has a separate replay. [Gluing](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPathGluing.lean#L62) |
| [018 · Counting best matches](families/018/) | Can the number of optimal assignments reveal a hidden shape? | Conditional Lean recovery theorem and finite searches on 2,048 classes. [Conditional proof](formalizations/THEOREMS.md#family-018) · [Counts](families/018/#how-many-comparisons-identify-the-pattern) · [Margin](families/018/ARITHMETIC.md) |
| [019 · A missing distance](families/019/) | What does dimension force, and how much error can it tolerate? | Lean ranges for six sites and a sharp unattained multiplier of eleven. [Sharp bound](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalChoiceProbeSharp.lean#L15) |

## Which arrangements can exist?

| Family | Central question | Evidence |
|---|---|---|
| [002 · Simultaneous closure](families/002/) | When do separate cycle tests imply a single set of heights? | [Written graph classification](preprints/overlap/). A separate [Lean proof](formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L64) checks all eight-site words in a fixed projection model. [Projection](families/002/#a-projection-with-a-forced-letter) · [Diagram](assets/bridges.svg) · [Forced letter](formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L70) |
| [009 · Fixed-length polygons](families/009/) | Which strings of positive, negative and flat bends can occur close to a convex planar ring? | [Written converse with prescribed zeros](preprints/puckering/), exact examples and a separate mirror theorem. [Theorem 1](preprints/puckering/9419aa0.pdf) |
| [010 · Local tests](families/010/) | How many turns must be checked together to detect a collision? | [Lean statements](formalizations/lean/TetraStereo/Combinatorics/HexagonCageResults.lean) and [finite replays](verification/). [Collision](formalizations/lean/TetraStereo/Combinatorics/HexagonStripThreshold.lean#L47) · [Release counts](formalizations/lean/TetraStereo/Combinatorics/HexagonOrbit.lean#L103) |
| [011 · Common realization](families/011/) | Can one placement satisfy every supplied geometric constraint? | [Lean decision theorem](formalizations/lean/TetraStereo/Combinatorics/UniversalResults.lean) and [exact coordinate example](verification/data/cyclotetradecane.json). [Decision](formalizations/lean/TetraStereo/Combinatorics/UniversalJoin.lean#L351) · [Separation](formalizations/THEOREMS.md#family-011) · [Arithmetic example](families/011/ARITHMETIC.md) |

## What counts as a different configuration?

| Family | Central question | Evidence |
|---|---|---|
| [003 · Straight-edge motion](families/003/) | Can an unknotted cage differ from its mirror? | Written classification and exact enumeration of 486,720 graph and point-order combinations. [Enumeration](families/003/#evidence-and-boundary) |
| [006 · Configuration spaces](families/006/) | When do motion and a single atom correspondence identify two structures? | Lean lemmas on connected cells and relabeling. The general semialgebraic decision argument is written. [Relabelling](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ConfigurationSpaceCells.lean#L112) |
| [007 · Structure exchange](families/007/) | Can a conversion silently double the number of possible answers? | Lean completion counts and version-specific tests of 621 partial and complete observations. [Partition](formalizations/THEOREMS.md#family-007) · [Conversion test](families/007/#what-disappears) |
| [008 · Chords and shapes](families/008/) | How can a musical ambiguity become a tool for measuring molecular shape? | [Recorded examples](experiments/), exact finite counts and a [molecular construction](preprints/fiber/). [Census](families/008/#turn-each-chord-into-a-measuring-tool) · [Rounding](families/008/#does-the-difference-survive-rounding) · [Shift tests](families/008/ARITHMETIC.md) |

## What does arithmetic reveal?

| Family | Central question | Evidence |
|---|---|---|
| [001 · Empty simplices](families/001/) | How many independent generators can a lattice quotient require? | [Lean proofs and manuscript](preprints/empty-simplices/2026-12-15/) for the logarithmic deficit, its leading term and a two-series classification. The exact coefficient remains open. [Growth formula](preprints/empty-simplices/2026-12-15/#what-is-the-leading-constant) · [Logarithmic bound](preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexOrdinary.lean#L100) · [Limit](preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexLimit.lean#L55) |
| [004 · Binary coverage](families/004/) | Can the same decoder coexist with a different number of missing lattice classes? | [Written sharp bound](preprints/seam/), supporting Lean lemmas and [explicit examples](preprints/one-decoder/). [Supporting lemmas](formalizations/THEOREMS.md#family-004) |
| [005 · Parity under joining](families/005/) | Can every proper connected part pass a test while the whole tree fails? | [Written tree construction](preprints/join/) with hidden coordinates and finite checks. [Theorem 3](preprints/join/9419aa0.pdf#page=5) |
| [020 · Arithmetic reconstruction](families/020/) | Can a difference between two averages isolate a hidden prime? | [Lean decoding theorems](formalizations/arithmetic/), [written reductions](preprints/arithmetic/), [finite checks](verification/#check-the-arithmetic-in-family-020) and an open question about obtaining the measurements. [Proofs](formalizations/THEOREMS.md#family-020) · [Notes](preprints/arithmetic/notes/DISCOVERIES.md) · [Examples](preprints/arithmetic/notes/196-interval-masses.md) · [Written reduction](preprints/arithmetic/notes/02-linear-reduction.md) |

## Related studies

[Spin and resonance](preprints/#spin-and-resonance) · [Papers by subject](preprints/) · [Molecular examples](FINDINGS.md) · [Rounding test](verification/#check-a-molecular-shape-after-rounding)

### Reconstruction and ring geometry

[**Which forces can a ring hide?**](preprints/mechanical-refocusing/2026-12-22/) · The [paper](https://hexagonmath.org/2612.06111v1) asks when two spring systems give the same reachable destinations for every launch budget. The [registered Lean proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000176&version=1) covers the graph-rank step in Theorem E5a.

[**Can common return counts reconstruct every move?**](preprints/reversible-reconstruction/2026-12-18/reversible-reconstruction.pdf) · A seven-state example connects permutation actions to labelled rings. [General theorem](preprints/reversible-reconstruction/2026-12-16/#2-the-reconstruction-theorem) · [Ring construction](preprints/reversible-reconstruction/2026-12-16/#91-reconstruction-using-rings-of-degree-at-most-three) · [Verification guide](preprints/reversible-reconstruction/2026-12-16/verification.md)

[**What a ring measurement preserves**](preprints/ring-observations/2026-12-16/) · 15 studies on hidden orientations, motion, recurrence and the information lost in pooled counts.

[**Three counts recover the prime period of a damaged ring**](preprints/ring-witnesses/2026-12-16/) · Exact pooled counts, single-site measurements, noisy feedback and the arithmetic of return times. [Proof index](preprints/ring-witnesses/2026-12-16/RESULTS.md)

[Ring class from 216 points](formalizations/twelve-cell/coordinates.md) · How shared endpoints resolve four ties even after permuting the atoms. [Coordinate proofs](formalizations/twelve-cell/coordinates.md#proof-register)

[Twelve-cell reconstruction](formalizations/twelve-cell/) · A one-bit test, four ambiguous pairs and a sharp difference between a fixed and an adaptive measurement. [Proof register](formalizations/twelve-cell/#proof-register)

**Beyond the numbered families** · [Eight further studies in ring geometry](preprints/geometry/2026-12-15/) cover chirality, measurement error, clearance in cages and inverse design. The [supplementary register](preprints/geometry/2026-12-15/ASSERTIONS.md) connects 223 entry checks to their Lean statements.

### Split Langevin dynamics

How much information about a launch velocity survives in a position record? The [phase transition paper](https://hexagonmath.org/2612.06161v2) studies the change in recoverability at midpoint timing. [Brownian switching](https://hexagonmath.org/2612.06164v2) quantifies the cost of deciding when to stop. See the [Brownian construction and eight-step example](preprints/split-langevin/2026-12-22/switch-proofs.pdf), the [revision 2 proof map](preprints/split-langevin/2026-12-22/revision-2/claims.md) and the [five Palomar registrations](preprints/split-langevin/2026-12-22/#standalone-lean-4371-proofs).

### Gaussian filtrations

[**One geometry for overlapping observations**](preprints/gaussian-flags/product-paths/) · [Global addition](preprints/gaussian-flags/product-paths/lean/TetraStereo/Combinatorics/ScopeGlobal.lean#L17) · [Independence](preprints/gaussian-flags/product-paths/lean/TetraStereo/Combinatorics/ScopeIndependent.lean#L40) · [Replay](preprints/gaussian-flags/product-paths/reproduction.zip)

[**What survives when you copy the whole experiment?**](preprints/gaussian-flags/replication/) · [Matrix replication](preprints/gaussian-flags/replication/lean/TetraStereo/Combinatorics/LossAlphabetReplication.lean#L27) · [374-module archive](preprints/gaussian-flags/replication/reproduction.zip)

[**A reading for every finite equal-cell path**](preprints/gaussian-flags/finite-paths/) · [Metric, separation and sums](preprints/gaussian-flags/finite-paths/lean/TetraStereo/Combinatorics/LossGridReading.lean) · [347-module archive](preprints/gaussian-flags/finite-paths/reproduction.zip)

[**Different finite maps, one Gaussian reading**](preprints/gaussian-flags/bit-stability/) · [Five checked statements](preprints/gaussian-flags/bit-stability/lean/TetraStereo/Combinatorics/StableReadings.lean) · [312-module archive](preprints/gaussian-flags/bit-stability/reproduction.zip)

[**A six-way choice and two ways to flip it**](preprints/gaussian-flags/alphabet-routes/) · [Exact composition](preprints/gaussian-flags/alphabet-routes/lean/TetraStereo/Combinatorics/RadixRoutes.lean#L37) · [The six-outcome theorem](preprints/gaussian-flags/alphabet-routes/lean/TetraStereo/Combinatorics/RadixSix.lean#L65) · [Archive](preprints/gaussian-flags/alphabet-routes/reproduction.zip)

[**A continuum of Gaussian readings from countably many bits**](preprints/gaussian-flags/rank-limits/) · [Arbitrary splits](preprints/gaussian-flags/rank-limits/#what-survives-an-arbitrary-split) · [246-module package](preprints/gaussian-flags/rank-limits/reproduction.zip)

[**Equal-cell paths and Gaussian limits**](preprints/gaussian-flags/uniform-paths/) · [Exact independence on changing supports](preprints/gaussian-flags/uniform-paths/#exact-independence-with-changing-supports) · [186-module package](preprints/gaussian-flags/uniform-paths/reproduction.zip)

[**Gaussian pairs of compound readings**](preprints/gaussian-flags/harmonic-witnesses/) · [Fixed geometry and external dependency](preprints/gaussian-flags/harmonic-witnesses/#what-supplies-the-table) · [162-module package](preprints/gaussian-flags/harmonic-witnesses/reproduction.zip)

[**One signed table for every primitive pair**](preprints/gaussian-flags/signed-selection/) · [Harmonic stage hypotheses](preprints/gaussian-flags/signed-selection/#where-the-existence-proof-stands) · [Replay](preprints/gaussian-flags/signed-selection/reproduction.zip)

[**What forces a Gaussian pair?**](preprints/gaussian-flags/rank-realization/) · [Joint law from ranks](preprints/gaussian-flags/rank-realization/lean/TetraStereo/Combinatorics/JointCuts.lean) · [How fast may the number of copies grow?](preprints/gaussian-flags/rank-realization/#how-fast-may-the-number-of-copies-grow)

[**How do we construct a coherent model?**](preprints/gaussian-flags/coherent-uniform/) · [The two gate tests](preprints/gaussian-flags/coherent-uniform/Construction.md) · [Selecting the ranks](preprints/gaussian-flags/coherent-uniform/Selection.md) · [External input](preprints/gaussian-flags/coherent-uniform/Consistency.md)

[**Why is median overlap automatic?**](preprints/gaussian-flags/automatic-median/) · [The median criterion](preprints/gaussian-flags/threshold/Median.md) · [Eight outcomes](preprints/gaussian-flags/threshold/Arithmetic.md) · [Exact cost of seven lines](preprints/gaussian-flags/conditional-grid/Packing.md)

[**What is the best possible two-level error?**](preprints/gaussian-flags/optimal-gap/) · [Four comparisons force ½](preprints/gaussian-flags/optimal-gap/POLAR.md) · [Rare switches approach ½](preprints/gaussian-flags/optimal-gap/RARE.md) · [The arbitrary-score bound](preprints/gaussian-flags/optimal-gap/TILT.md) · [Kernel replay](preprints/gaussian-flags/optimal-gap/fresh-replay.log)

[**Why does the mean error exceed 3/140?**](preprints/gaussian-flags/arithmetic-depth/) · [Seven lines and 84 comparisons](preprints/gaussian-flags/arithmetic-depth/GAP.md) · [Metric argument](preprints/gaussian-flags/arithmetic-depth/MOMENT.md) · [Kernel replay](preprints/gaussian-flags/arithmetic-depth/fresh-replay.log)

[**What information must a sum leave unresolved?**](preprints/gaussian-flags/four-frames/) · [Matching and the one-quarter bound](preprints/gaussian-flags/four-frames/MATCHING.md) · [The exponent 12](preprints/gaussian-flags/four-frames/SHIFT12.md) · [Ordered directions](preprints/gaussian-flags/four-frames/FOUR.md)

[**Can all 29 independent cycles be checked at once?**](preprints/gaussian-flags/one-octagon/) · [Group equation](preprints/gaussian-flags/one-octagon/ONE.md) · [The 1/2 example](preprints/gaussian-flags/four-directions/FOUR.md) · [Quantitative symmetry obstruction](preprints/gaussian-flags/one-octagon/SQUARES.md)

[**What can two readings tell us about a third?**](preprints/gaussian-flags/) · Two Gaussian filtration systems agree on every pair and differ on triples. [Proof of the gap](preprints/gaussian-flags/absolute-independence/HISTORY.md) · [Covariance and addition](preprints/gaussian-flags/absolute-independence/REDUCTION.md) · [Six readings and the seventh](preprints/gaussian-flags/nested-geometry/)

[**How do seven readings fit in one rational geometry?**](preprints/gaussian-flags/seven-closure/) · [Threshold equality](preprints/gaussian-flags/seven-closure/DIGITS.md) · [Exact independence](preprints/gaussian-flags/seven-closure/INDEPENDENCE.md) · [Metric midpoint](preprints/gaussian-flags/seven-closure/MIDPOINT.md) · [Formal scope](preprints/gaussian-flags/seven-closure/FORMAL.md)

[**Can a finite test certify independence?**](preprints/gaussian-flags/rational-approximation/) · [One chain for every bin](preprints/gaussian-flags/rational-approximation/INDEPENDENCE.md) · [Obstructions](preprints/gaussian-flags/rational-approximation/LIMITS.md)

[**Can averaging erase the error in seven readings?**](preprints/gaussian-flags/transport-gap/) · [Six comparisons](preprints/gaussian-flags/transport-gap/PROOF.md) · [Lean proof](preprints/gaussian-flags/transport-gap/lean/TetraStereo/Combinatorics/FlagCost.lean#L2457)

### Lattices and zero sums

[**The largest maximal hollow lattice polytope**](preprints/averkov/2026-12-20/) · The sharp volume bound in every positive dimension and the unique equality class in Averkov’s Conjecture 8. [Paper](preprints/averkov/2026-12-20/Averkov.pdf) · [Proof guide](preprints/averkov/2026-12-20/lean/)

[**One exceptional direction in dimension six**](preprints/zakharov/six-2026-12-18/) · A coordinate replacement and an exact criterion for Zakharov’s conjecture. Dimension six remains open. [Checked results](preprints/zakharov/six-2026-12-18/docs/papers/zakharov-descent/FORMALIZATION.md) · [Replay](preprints/zakharov/six-2026-12-18/#reproduction)

[**Stabilization in dimension five**](preprints/zakharov/2026-12-15/) · A geometric maximum governs zero sums over every sufficiently large prime field. [Proof and scope](preprints/zakharov/2026-12-15/zakharov/)

[**An explicit prime cutoff in dimension five**](preprints/zakharov/threshold-2026-12-16/) · Both maxima agree above T(106). [Proof](preprints/zakharov/threshold-2026-12-16/PROOF.md) · [Replay](preprints/zakharov/threshold-2026-12-16/REPLAY.md)

[**Why 124 vertices are impossible**](preprints/zakharov/endpoint-2026-12-16/) · Lean verifies 42 ≤ *L*(5) ≤ 123 and *L*(4) ≤ 33. [Proof and replay](preprints/zakharov/endpoint-2026-12-16/REPLAY.md)

[**Counting vertices in dimensions four and five**](preprints/zakharov/reflections-2026-12-16/) · [Simultaneous reflections](preprints/zakharov/reflections-2026-12-16/reflections/), [the exact maximum on a restricted grid](preprints/zakharov/reflections-2026-12-16/center/FULL.md) and the [distinction between written and kernel-checked results](preprints/zakharov/reflections-2026-12-16/REPLAY.md).

[**The 43-point question**](preprints/zakharov/ideal-tests-2026-12-15/) · A characteristic-zero criterion and one integer per size. [Determinant and volume tests](preprints/zakharov/bounded-tests-2026-12-15/)

[**The sharp limit of local selection tests**](preprints/hollow-selection/2026-12-15/) · Proved the sharp testing depth for disjoint supports over an odd prime field, including the failure of any prescribed finite number of hollow sets to meet all supports in the examples.

#### Earlier bounds and intermediate steps

[**Eleven sizes remain in the prime comparison**](preprints/zakharov/axes-2026-12-15/) · A numerical cutoff through dimension four and a finite comparison in dimension five. [Lean statements](formalizations/THEOREMS.md#eleven-size-tests)

[**Twelve lines rule out a six-point gap**](preprints/zakharov/kernel-2026-12-15/) · Small integer equations transfer the [exceptional configuration](preprints/zakharov/rigidity-2026-12-15/) between fields. [Lean statements](formalizations/THEOREMS.md#the-five-point-bound)

[**A common maximizer for many moduli**](preprints/zakharov/moduli-2026-12-15/) · Prime powers, composite lengths, and a six-point example with a last success at 71. [Lean statements](formalizations/THEOREMS.md#prime-powers-and-products)

[**Local and global affine readings**](preprints/zakharov/transport-2026-12-15/) · A finite test for 43 points, a numerical upper cutoff and [42 points outside all affine ternary models](preprints/zakharov/transport-2026-12-15/GEOMETRY.md).

[**Direct descent in dimension five**](preprints/zakharov/descent-2026-12-15/) · Four independent readings suffice. With three, a failure requires four incompatible directions.

[**Why 126 vertices are impossible**](preprints/zakharov/lattice-2026-12-16/) · Lean verifies 42 ≤ *L*(5) ≤ 125. [Proof and replay](preprints/zakharov/lattice-2026-12-16/REPLAY.md)

[**Why 125 vertices are impossible**](preprints/zakharov/two-2026-12-16/) · Lean verifies 42 ≤ *L*(5) ≤ 124. [Proof and replay](preprints/zakharov/two-2026-12-16/REPLAY.md)

[**At most two private lattice points per support**](preprints/zakharov/three-2026-12-16/) · A necessary condition at 124 vertices. [Proof and replay](preprints/zakharov/three-2026-12-16/REPLAY.md)

[**At most one support can have two private lattice points**](preprints/zakharov/interior-2026-12-16/) · A global restriction at 124 vertices and [cubic separation in dimension four](preprints/zakharov/interior-2026-12-16/lean/TetraStereo/Combinatorics/InteriorResult.lean#L21). [Verification](preprints/zakharov/interior-2026-12-16/REPLAY.md)

[**Repetitions modulo three**](preprints/zakharov/endpoint-2026-12-16/congruences/) · Two sharp conditional bounds, [coordinate examples](preprints/zakharov/endpoint-2026-12-16/congruences/#sharp-examples) and [kernel replay](preprints/zakharov/endpoint-2026-12-16/congruences/REPLAY.md).

[**A point that passes the cubic tests needs five labels**](preprints/zakharov/ratio-2026-12-16/) · A conditional separation theorem in four dimensions.

### Constraints and uncertainty

[**When does a single rational step decide feasibility?**](preprints/closed-search/2026-12-15/) · Proved that the pole and plane-pair search is exact for every nonnegative step. This discharges the geometric premise of the strict comparison theorem.

[**One rational step preserves all comparison signs**](preprints/strict-comparisons/2026-12-15/) · Proved a uniform sign interval for a finite algebraic search with strict carrier comparisons and isolated the geometric premise [now proved here](preprints/closed-search/2026-12-15/).

[**A small angular tolerance can demand arbitrarily many tests**](preprints/small-tolerances/2026-12-15/) · Proved an explicit interval of squared tolerances supporting arbitrarily large deletion-minimal families of rational probes.

[**An invisible tilt can hide a real difference**](preprints/projector-collisions/2026-12-15/) · Proved the local dichotomy for affine measurements of independent unit projectors and its signed triene specialization.

[**Removing one direction can restore a common orientation**](preprints/essential-carriers/2026-12-15/) · Proved the strict-carrier obstruction for every length, with distinct rational sites, nonintersecting nonincident bonds and an explicit minimal subsystem.

[**One circuit for every order of contact**](preprints/triene-jets/2026-12-15/) · Proved exact local lifts and compatibility across truncations for rational circuits on triene chains.

[**A test for proposed recovery exponents**](preprints/uncertainty-exponents/2026-12-15/) · Characterized two-point recovery exponents within a specified class of rational formulas by a necessary and sufficient clipping identity.

[**Two rings per multiplication**](preprints/triene-circuits/2026-12-15/) · Proved the realization of rational straight-line circuits on a box by a connected triene chain with affine measurement constraints.

[**A single sum carries the entire measurement field**](preprints/radical-chain/2026-12-15/) · Proved exact degrees for a connected chain of trienes driven by one rational seed and a repeated quartic observation rule.

## Editions and data

[**Draft manuscripts, source and evidence**](manuscript/) · [Offline study packages](verification/packages/)

[Stereolib source snapshot](https://github.com/graviterra/stereolib/tree/a03da418a67a4122d98554c581d9f0e74ff4c3f0) · [Question catalogue](catalogue/questions.csv) · [Proof register](formalizations/manifest.json)

[How to interpret evidence](METHODOLOGY.md) · [Latest changes](HISTORY.md) · [Home](README.md)
