# How to check a claim

[Offline checks](#start-with-the-offline-checks) · [Lean evidence](#read-the-lean-evidence) · [File hashes](SHA256SUMS) · [Source boundaries](#source-boundaries) · [Papers](../preprints/)

| Area | Reproduction guides |
|---|---|
| Lattice and finite geometry | [Averkov](#averkovs-conjecture-8) · [Zakharov](#zakharovs-conjecture-in-dimension-five) · [Empty simplices](#empty-lattice-simplices) |
| Reconstruction | [Closure rigidity](#closure-rigidity) · [Exact integer delay](#exact-integer-delay) · [Mechanical refocusing](#mechanical-refocusing) · [Independent composition](#independent-composition) · [Reversible moves](#reversible-moves) · [Binary rings](#binary-rings) · [Arithmetic](#check-the-arithmetic-in-family-020) |
| Probability and physics | [Split Langevin](#split-langevin-dynamics) · [Gaussian filtrations](#gaussian-filtrations) · [Spin and resonance](#spin-and-resonance) |
| Geometry | [Rings](#ring-geometry) · [Constraints](#constraints-and-uncertainty) · [Rounded distances](#check-a-molecular-shape-after-rounding) · [Families 012–019](#study-packages) |

## Start with the offline checks

From the collection root, use Python 3.11 or newer with the standard library. In a Git checkout, use the original LF line endings.

```sh
python3 -B verification/check.py
```

The checker verifies [file digests](SHA256SUMS), the paper and question indexes, [theorem names and links](../formalizations/THEOREMS.md) against the [register](../formalizations/manifest.json), local declaration lines and both listening files. It independently enumerates 256 projected words and counts the matches of the four-note stencils. For the original library it reads 87 package references. Match a downloaded ZIP to [the original checksums](records/stereolib-packages.sha256). For families 012–019 it checks the versioned paths in each guide against the [register](../formalizations/manifest.json) and totals the recorded assertion counts. The offline checker downloads nothing and does not verify remote files.

The original [Stereolib library](../preprints/library.csv) is pinned to revision `9419aa0`. Two 14 December development archives supply the local geometry extracts. The [studies in families 012–019](../preprints/) use a [second Stereolib revision](https://github.com/graviterra/stereolib/commit/a03da418a67a4122d98554c581d9f0e74ff4c3f0). The [manuscript archive](../manuscript/) includes the drafts and verification data. All [106 study packages](packages/) are available offline and covered by the edition manifest. Use the package checksums to verify each ZIP. Where the register describes remote sources it still refers to the historical pinned revision.

## Closure rigidity

[When does one observation determine every future experiment?](../preprints/closure-rigidity/2026-12-25/) has [93 selected statements](https://github.com/graviterra/reconstruction-proofs/blob/541e1c7eca979b990518a84dc590edb0098a7cb5/closure-rigidity/THEOREMS.md) in a standalone Lean 4.37.1 project. The [evidence directory](https://github.com/graviterra/reconstruction-proofs/tree/541e1c7eca979b990518a84dc590edb0098a7cb5/closure-rigidity/verification) records sandboxed local acceptance by Lean, Nanoda and Con-Ron and a separate replay of 29 local modules and Solution. The six-paper series below has its own inventory.

## Exact integer delay

[Paper and proofs](../preprints/integer-delay/2026-12-23/) · [Hexagon 2612.06621v1](https://hexagonmath.org/2612.06621v1) · [PALOMAR-2026-12-24-000173 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000173&version=1) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51371943167) · [Preserved source](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-24-000173-v1%2F95ee6f9ea5f17c69b340275c7c0a0652d7a280b3) · [Checksums](records/integer-delay.sha256)

Palomar verified [eight declarations](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/comparator-integer-delay.json) at [commit `95ee6f9`](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3) on Lean 4.37.1. The [proof ZIP](../preprints/integer-delay/2026-12-23/palomar-integer-delay.zip) contains the [comparison report](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/verification/report.json) and [local replay log](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/verification/checker.log). Run `sha256sum -c verification/records/integer-delay.sha256` from the repository root. Extract the proof ZIP into an empty directory to check its own `SHA256SUMS`.

## Mechanical refocusing

[Paper and proof guide](../preprints/mechanical-refocusing/2026-12-22/) · [PALOMAR-2026-12-22-000176 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000176&version=1) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51122275141) · [Preserved source](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-22-000176-v1%2F6016201bbfcf3d09fe17473037be01ce8abfa77d)

The [full Lean 4.28.0 study](../preprints/mechanical-refocusing/2026-12-22/lean/) includes the cumulative replay record for 691 local modules. The [package checksums](records/mechanical-refocusing.sha256) cover the complete TeX upload and the Lean distribution.

The standalone comparison uses [`comparator-refocusing.json`](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/comparator-refocusing.json) at [commit `6016201`](https://github.com/graviterra/mathematics/tree/6016201bbfcf3d09fe17473037be01ce8abfa77d) with Lean 4.37.1. It checks [the generic graph-rank assertion](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/TetraStereo/Rank.lean#L24) in Theorem E5a. The [local reproduction instructions](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/verification/README.md) describe the independent statement and kernel checks.

## Independent composition

[Edition checksums](records/reconstruction.sha256) · [Proof and source inventory](../preprints/reconstruction/2026-12-22/VERIFICATION.md) · [Comparison records](../preprints/reconstruction/2026-12-22/palomar/)

The [79 projects](../preprints/reconstruction/2026-12-22/palomar/commits.csv) passed local Comparator checks for [734 targets](../preprints/reconstruction/2026-12-22/target-index.csv) with Lean 4.37.1, NanoDa and con-ron. The [receipts](../preprints/reconstruction/2026-12-22/records/kernel-checks.md) cover 26 new projects, 33 revalidated projects and 20 revised projects across [Paper 2](../preprints/reconstruction/2026-12-22/palomar/prediction.md), [Paper 4](../preprints/reconstruction/2026-12-22/palomar/composition.md#the-exact-cost-of-erasures-in-two-probe-reconstruction) and [Paper 5](../preprints/reconstruction/2026-12-22/palomar/delay.md). The earlier development archive contains 995 distinct modules, including 833 with recorded Lean 4.28.0 replay.

## Reversible moves

[**Theorem 1 · 18 December edition**](../preprints/reversible-reconstruction/2026-12-18/) · [Standalone proof](https://github.com/graviterra/mathematics/tree/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e) · [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50387955010) · [Local verification](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/VERIFICATION.md) · [Checksums](records/reversible-reconstruction-2026-12-18.sha256). Local statement comparison and axiom checks passed. Lean, NanoDa and con-ron accepted the proof export.

[Universal reconstruction of finite systems of reversible moves](../preprints/reversible-reconstruction/2026-12-16/verification.md) · [PDF](../preprints/reversible-reconstruction/2026-12-16/universal-reconstruction.pdf) · [Source archive](../preprints/reversible-reconstruction/2026-12-16/reproduction.zip) · [Checksums](records/reversible-reconstruction.sha256). Run `sha256sum --check verification/records/reversible-reconstruction.sha256` from the repository root. The [inspection guide](../preprints/reversible-reconstruction/2026-12-16/BUILDING.md) covers 36 checked targets and their local dependencies.

## Binary rings

[Exact order of binary ring measurements](../preprints/ring-order/2026-12-16/REPLAY.md) · [Three archive checksums](records/ring-order.sha256). The package contains 294 Lean modules, a separate replay for the 15 additions, an integer census through length 21 and a direct check through length 13.

The supplements on prime-ring recovery share a nested set of Lean sources. Each archive preserves its own build plan, kernel replay log and hash manifest. In the twelve-offset revision all 646 modules were replayed, including the 156 additions since the direction release.

| Study | Lean modules | Additions replayed | Archive checksum |
|---|---:|---:|---|
| [Rooted reconstruction](../preprints/ring-order/2026-12-16/rooted/REPLAY.md) | 421 | 29 | [SHA-256](records/ring-order-rooted.sha256) |
| [Quadratic decoder](../preprints/ring-order/2026-12-16/decoder/REPLAY.md) | 456 | 35 | [SHA-256](records/ring-order-decoder.sha256) |
| [Return and obstruction](../preprints/ring-order/2026-12-16/return/REPLAY.md) | 471 | 15 | [SHA-256](records/ring-order-return.sha256) |
| [Direction selection and growth](../preprints/ring-order/2026-12-16/direction/REPLAY.md) | 490 | 19 | [SHA-256](records/ring-order-direction.sha256) |
| [Twelve offsets at every prime](../preprints/ring-order/2026-12-21/REPLAY.md) | 646 | 156 | [SHA-256](records/ring-order-twelve.sha256) |

[Safe primes, selector failure and phase consistency](../preprints/ring-order/2026-12-16/selector/REPLAY.md) · [Archive checksum](records/ring-order-selector.sha256). The supplement contains 392 Lean modules. All 42 additions passed a separate kernel replay.

[Prime bounds and the eight-site test](../preprints/ring-order/2026-12-16/prime/REPLAY.md) · [Archive checksum](records/ring-order-prime.sha256). The supplement contains 350 Lean modules. The 36 additions passed a separate kernel replay.

[Unrestricted ring bound](../preprints/ring-order/2026-12-16/fourier/REPLAY.md) · [Archive checksum](records/ring-order-fourier.sha256). The supplement contains 314 Lean modules. The 20 additions passed a separate kernel replay.

[Ring observations and motion](../preprints/ring-observations/2026-12-16/) · 15 source packages with [SHA-256 checksums](records/ring-observations.sha256). Run `sha256sum --check verification/records/ring-observations.sha256` from the repository root, then verify the enclosed manifests after extracting each ZIP separately. The [1,470-site verification](../preprints/ring-observations/2026-12-16/four-counts/) includes an exact calculation with a saved output.

[Three counts recover the prime period of a damaged ring](../preprints/ring-witnesses/2026-12-16/REPLAY.md) · Separate kernel replay of 371 modules, 104 fixed-pair witnesses, a partial adaptive obstruction and six registered-site strategies. [Archive checksum](records/ring-witnesses.sha256)

## Split Langevin dynamics

| Published revision | Palomar registrations |
|---|---|
| [Statistical phase transition · 2612.06161v2](https://hexagonmath.org/2612.06161v2) | [Exact launch](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1) · [Two noise scales](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) |
| [Brownian switching · 2612.06164v2](https://hexagonmath.org/2612.06164v2) | [Switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) · [Prediction](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) · [Inverse readings](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000014&version=1) |

For each registration, the [proof table](../preprints/split-langevin/2026-12-22/#standalone-lean-4371-proofs) gives the pinned source, compared Lean declaration and verification runs. For the full set of numbered results, see the [revision 2 coverage table](../preprints/split-langevin/2026-12-22/revision-2/claims.md).

To verify the [revision 2 PDFs, TeX and Lean archives](../preprints/split-langevin/2026-12-22/revision-2/), run `(cd preprints/split-langevin/2026-12-22/revision-2 && sha256sum --check SHA256SUMS)` from the repository root.

For the [first edition](../preprints/split-langevin/2026-12-22/#first-edition), run `sha256sum --check verification/records/split-langevin.sha256` from the root and follow the [reproduction guide](../preprints/split-langevin/2026-12-22/verification.md). The [original archive](../preprints/split-langevin/2026-12-22/reproduction.zip) includes the 243 replayed Lean files, the audit and numerical checks.

## Gaussian filtrations

[**One geometry for overlapping observations**](../preprints/gaussian-flags/product-paths/) · [44 additional modules](../preprints/gaussian-flags/product-paths/lean/TetraStereo/Combinatorics/) · [Kernel replay](../preprints/gaussian-flags/product-paths/evidence/kernel.log) · [Combined archive](../preprints/gaussian-flags/product-paths/reproduction.zip) · [Checksums](records/gaussian-flags.sha256)

[**A continuum of Gaussian readings**](../preprints/gaussian-flags/rank-limits/) · [60 additional replays](../preprints/gaussian-flags/rank-limits/evidence/kernel.log) · [246-module package](../preprints/gaussian-flags/rank-limits/reproduction.zip)

[**Equal-cell paths and Gaussian limits**](../preprints/gaussian-flags/uniform-paths/) · [24 additional replays](../preprints/gaussian-flags/uniform-paths/evidence/kernel.log) · [186-module package](../preprints/gaussian-flags/uniform-paths/reproduction.zip)

[**Harmonic witnesses and compound Gaussian pairs**](../preprints/gaussian-flags/harmonic-witnesses/) · [75 additional replays](../preprints/gaussian-flags/harmonic-witnesses/evidence/kernel.log) · [162-module package](../preprints/gaussian-flags/harmonic-witnesses/reproduction.zip)

[**Signed rank tests**](../preprints/gaussian-flags/signed-selection/) · [13 additional replays](../preprints/gaussian-flags/signed-selection/evidence/kernel.log) · [87-module package](../preprints/gaussian-flags/signed-selection/reproduction.zip)

[**Finite rank tests and Gaussian pairs**](../preprints/gaussian-flags/rank-realization/) · [74 kernel replays](../preprints/gaussian-flags/rank-realization/evidence/kernel.log) · [Scope](../preprints/gaussian-flags/rank-realization/#what-remains-in-the-full-construction) · [Archive](../preprints/gaussian-flags/rank-realization/reproduction.zip)

[**A coherent model from two signed bit orbits**](../preprints/gaussian-flags/coherent-uniform/#verification) · [Four local kernel replays](../preprints/gaussian-flags/coherent-uniform/evidence/kernel.log) · [External dependence](../preprints/gaussian-flags/coherent-uniform/Consistency.md) · [Archive](../preprints/gaussian-flags/coherent-uniform/reproduction.zip)

[**Automatic median overlap**](../preprints/gaussian-flags/automatic-median/#verification) · [Three kernel replays](../preprints/gaussian-flags/automatic-median/evidence/kernel.log) · [Archive](../preprints/gaussian-flags/automatic-median/reproduction.zip)

[**One median test**](../preprints/gaussian-flags/threshold/#replay) · [Six kernel replays](../preprints/gaussian-flags/threshold/evidence/kernel.log) · [392 partitions](../preprints/gaussian-flags/threshold/evidence/finite.log) · [Archive](../preprints/gaussian-flags/threshold/reproduction.zip)

[**Seven line errors and the conditional grid**](../preprints/gaussian-flags/conditional-grid/#verification-and-scope) · [Seven kernel replays](../preprints/gaussian-flags/conditional-grid/evidence/kernel.log) · [Finite tables](../preprints/gaussian-flags/conditional-grid/evidence/finite.log) · [Archive](../preprints/gaussian-flags/conditional-grid/reproduction.zip)

[**Sharp two-level limit and uniform frame bound**](../preprints/gaussian-flags/optimal-gap/) · [21-module replay](../preprints/gaussian-flags/optimal-gap/fresh-replay.log) · [Archive](../preprints/gaussian-flags/optimal-gap/reproduction.zip) · [Checksums](records/gaussian-flags.sha256)

[**The finite rational gap**](../preprints/gaussian-flags/arithmetic-depth/) · [Seven-module replay](../preprints/gaussian-flags/arithmetic-depth/fresh-replay.log) · [Archive](../preprints/gaussian-flags/arithmetic-depth/reproduction.zip) · [Checksums](records/gaussian-flags.sha256)

[**Information and four comparisons**](../preprints/gaussian-flags/four-frames/) · [Six-module replay](../preprints/gaussian-flags/four-frames/fresh-replay.log) · [Archive](../preprints/gaussian-flags/four-frames/reproduction.zip) · [Checksums](records/gaussian-flags.sha256)

[**29 cycles and one equation**](../preprints/gaussian-flags/one-octagon/) · [Seven-module replay](../preprints/gaussian-flags/one-octagon/fresh-replay.log) · [Archive](../preprints/gaussian-flags/one-octagon/reproduction.zip) · [Four-direction matrix replay](../preprints/gaussian-flags/four-directions/fresh-replay.log) · [Matrix archive](../preprints/gaussian-flags/four-directions/reproduction.zip) · [Checksums](records/gaussian-flags.sha256)

[Gaussian filtrations](../preprints/gaussian-flags/) · [Two-bit replay](../preprints/gaussian-flags/absolute-filtration/#reproduction) · [Independence replay](../preprints/gaussian-flags/absolute-independence/#replay) · [Nested covariance](../preprints/gaussian-flags/nested-geometry/#verification) · [Archive checksums](records/gaussian-flags.sha256)

[**Seven Gaussian readings**](../preprints/gaussian-flags/seven-closure/) · [Integral midpoint theorem](../preprints/gaussian-flags/seven-closure/MIDPOINT.md) · [Formal scope and replay instructions](../preprints/gaussian-flags/seven-closure/FORMAL.md) · [Kernel log](../preprints/gaussian-flags/seven-closure/fresh-replay.log) · [Archive checksums](records/gaussian-flags.sha256)

[**Finite rational independence**](../preprints/gaussian-flags/rational-approximation/) · [Six Lean modules](../preprints/gaussian-flags/rational-approximation/lean/TetraStereo/Combinatorics/) · [Fresh kernel replay](../preprints/gaussian-flags/rational-approximation/fresh-replay.log) · [Archive checksums](records/gaussian-flags.sha256)

[**Six signed comparisons**](../preprints/gaussian-flags/transport-gap/) · [Proof map](../preprints/gaussian-flags/transport-gap/PROOF.md) · [Archive](../preprints/gaussian-flags/transport-gap/reproduction.zip) · [Fresh kernel replay](../preprints/gaussian-flags/transport-gap/fresh-replay.log)

## Spin and resonance

[**Two versus three rounds of single-qubit measurements**](../preprints/quantum-rounds/2026-12-19/) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000096&version=1) · [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50741213814) · [Local Comparator report](https://github.com/graviterra/mathematics/blob/0a58a8fe4c5b323e89e8b58174f6295062b5ec58/verification/comparator.json) · [Lean 4.28.0 replay guide](../preprints/quantum-rounds/2026-12-19/VERIFICATION.md)

[**Clar readout · 18 December 2026**](../preprints/clar-readout/2026-12-18/verification.md) · [Proof inputs](../preprints/clar-readout/2026-12-18/lean/replay.tsv) · [Three exact checks](../preprints/clar-readout/2026-12-18/)

[**Clar numbers and spin measurements**](../preprints/clar-readout/2026-12-17/verification.md) · [Exact finite checks](../preprints/clar-readout/2026-12-17/check_clar_readout.py) · [Lean target hashes](../preprints/clar-readout/2026-12-17/lean/checked-targets.sha256)

[Benzene and fused-ring checks](../preprints/resonance/2026-12-17/BUILDING.md) · [Checked target hashes](../preprints/resonance/2026-12-17/lean/checked-targets.sha256) · [PDF and proof package digests](records/resonance.sha256)

[**Lattice quotients and ground-state symmetry · v2**](../preprints/spin-return/2026-12-18-v2/) · [Proof map](../formalizations/THEOREMS.md#from-lattice-quotients-to-ground-state-symmetry) · [Verification audit](../preprints/spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/verification-audit.md) · [First edition](../preprints/spin-return/2026-12-18/)

The [Lean sources](../preprints/spin-return/2026-12-18-v2/TetraStereo/) comprise 27 proof modules and a kernel checker. They cover the integer quotient, reconstruction for finite spin-½ exchange networks and the specialization to the eight-site ring. The [six Python checks](../preprints/spin-return/2026-12-18-v2/validation/) and [recorded outputs](../preprints/spin-return/2026-12-18-v2/verification/) cover finite examples, including the parameter sweeps and the two five-state points.

[Six-spin singlet return](../preprints/v6-reentry/2026-12-18/verification.md) · [Adversarial audit](../preprints/v6-reentry/2026-12-18/adversarial-audit.md)

[**Six-spin energy variance**](../preprints/v6-variance/2026-12-17/verification.md) · [Exact replay](../preprints/v6-variance/2026-12-17/check_v6_variance.py) · [Target hashes](../preprints/v6-variance/2026-12-17/lean/checked-targets.sha256) · [Release hashes](records/v6-variance.sha256)

## Ring geometry

[The information in failed permutations](../preprints/ring-branching/2026-12-19-counts/) · [12 additional replayed modules](../preprints/ring-branching/2026-12-19-counts/verification/) · [Source archive](../preprints/ring-branching/2026-12-19-counts/reproduction.zip)

[Ring symmetry and observation](../preprints/ring-branching/2026-12-19/) · [Lean proof map](../formalizations/THEOREMS.md#when-an-observation-keeps-a-lost-symmetry) · [Reproduction archive](../preprints/ring-branching/2026-12-19/reproduction.zip). Follow the archive guide to check the source files and inspect the Lean build plan before replaying the proofs. For the hydroquinone calculation, the cutoff uses distance in Å and the independent errors apply to squared distances in Å². The bound describes the idealized model.

[One base for every ring](../preprints/ring-readings/2026-12-16/one-base-for-every-ring.md) · [What an optimal reading must forget](../preprints/ring-readings/2026-12-16/what-an-optimal-reading-must-forget.md) · [Replay instructions](../preprints/ring-readings/2026-12-16/BUILDING.md) · [Checksums](records/ring-readings.sha256)

[Four marked positions on a ring](../preprints/four-marks/2026-12-16/BUILDING.md) · [Independent finite replay](../preprints/four-marks/2026-12-16/verify.mjs) · [PDF and proof package digests](records/four-marks.sha256)

The [eight further geometry studies](../preprints/geometry/2026-12-15/) have a [separate assertion register](../preprints/geometry/2026-12-15/ASSERTIONS.md) and [distribution checksums](records/geometry-supplement.sha256). The [supplementary checks](../preprints/geometry/2026-12-15/#how-to-check-a-result) explain how to compare the source and assertion lines with the portable packages. The offline edition checker covers file integrity for these additions.

## Constraints and uncertainty

[When does a single rational step decide feasibility?](../preprints/closed-search/2026-12-15/REPLAY.md) · 60 modules in the kernel replay. [Archive checksum](records/closed-search.sha256)

[One rational step preserves all comparison signs](../preprints/strict-comparisons/2026-12-15/REPLAY.md) · 9 modules in the kernel replay. [Archive checksum](records/strict-comparisons.sha256)

[A small angular tolerance can demand arbitrarily many tests](../preprints/small-tolerances/2026-12-15/REPLAY.md) · 59 modules in the kernel replay. [Archive checksum](records/small-tolerances.sha256)

[An invisible tilt can hide a real difference](../preprints/projector-collisions/2026-12-15/REPLAY.md) · 105 modules in the kernel replay. [Archive checksum](records/projector-collisions.sha256)

[Removing one direction can restore a common orientation](../preprints/essential-carriers/2026-12-15/REPLAY.md) · 58 modules in the kernel replay. [Archive checksum](records/essential-carriers.sha256)

[One circuit for every order of contact](../preprints/triene-jets/2026-12-15/REPLAY.md) · 121 modules in the kernel replay. [Archive checksum](records/triene-jets.sha256)

[A test for proposed recovery exponents](../preprints/uncertainty-exponents/2026-12-15/REPLAY.md) · 7 modules in the kernel replay. [Archive checksum](records/uncertainty-exponents.sha256)

[Two rings per multiplication](../preprints/triene-circuits/2026-12-15/REPLAY.md) · 111 modules in the kernel replay. [Archive checksum](records/triene-circuits.sha256)

[A single sum carries the entire measurement field](../preprints/radical-chain/2026-12-15/REPLAY.md) · 115 modules in the kernel replay. [Archive checksum](records/radical-chain.sha256)

## Check the arithmetic in family 020

For the 39 Lean entry checks, follow the [bounded replay](../formalizations/arithmetic/#replay-the-39-entry-checks). The Python command checks the index against the assertions and declaration lines. It invokes no compiler.

- For [008](../families/008/ARITHMETIC.md) it compares the 68 direct sums over 4,913 starts apiece with the permutation counts and confirms the 17 signatures.
- For [011](../families/011/ARITHMETIC.md) it enumerates 4,368 candidate lists of ten or eleven tests. On 14 fixed examples trial division supplies the 11 readings, then the decoder uses only the integer and those readings. The checker compares each reconstructed list of 31 masses with the stored digest.
- For [018](../families/018/ARITHMETIC.md#evidence-and-replay) run the separate replay at the end of the supplement. It checks the three margin ranges and 6,144 joint cases. The archived zero-margin lower bounds remain separate evidence.

The offline checker also checks the [notebook manifest](../preprints/arithmetic/notes/SHA256SUMS), compares each file with its [offline copy](packages/arithmetic.zip) and verifies the 293 links in the [numbered index](../preprints/arithmetic/notes/NOTE_INDEX.md). It reconstructs [the seven readings](../families/020/) using sets of squares modulo 3, 5 and 7 and verifies the fourth-power identity for every target.

For [the 140 recorded products](../preprints/arithmetic/notes/mean-batches.csv), the checker takes the two supplied factors, constructs all 125 grouped products per input and checks the 31 directions. It verifies the 4,340 integer identities and compares the 140 reference digests in the `averages` column. This tests the reference outputs. The search transcript in `digest`, the time bounds and the other trials require separate review.

[Replay instructions](../preprints/arithmetic/notes/REPLAY.md) give the sampling, search and hashing conventions. The [experiment register](../preprints/arithmetic/notes/evidence.csv) records the populations, comparators and limitations. Some checks require additional mathematical software.

## Averkov’s Conjecture 8

[**Theorem 1**](../preprints/averkov/2026-12-20/) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000095&version=1) · [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50740160904) · [Local Comparator report](https://github.com/graviterra/mathematics/blob/1e3d5de91f8c9ad3b7393b23494b5417d36efd74/verification/comparator.json)

Compare the [ordinary-volume statement](../preprints/averkov/2026-12-20/lean/TetraStereo/HollowLiteral.lean) with [Averkov’s conjecture](https://arxiv.org/pdf/1803.04852#page=10). The [report](../preprints/averkov/2026-12-20/lean/verification/) records the Lean 4.28.0 source build and the fresh replay of the combined environment. To reproduce it, extract the [standalone archive](../preprints/averkov/2026-12-20/lean-replay.zip) outside any Git checkout, verify its checksums and follow the [bounded build instructions](../preprints/averkov/2026-12-20/lean/REPLAY.md).

## Zakharov’s conjecture in dimension six

Verify `sha256sum -c verification/records/zakharov-six.sha256` before following the [replay instructions](../preprints/zakharov/six-2026-12-18/#reproduction). The [ledger](../preprints/zakharov/six-2026-12-18/docs/papers/zakharov-descent/FORMALIZATION.md) lists the assumptions in each Lean theorem. The [tetrahedron census](../preprints/zakharov/six-2026-12-18/validation/check_zakharov_binary_faces.py) is a separate Python check. The universal replacement step is open.

## Zakharov’s conjecture in dimension five

The [explicit threshold proof](../preprints/zakharov/threshold-2026-12-16/) has 712 project modules. Verify `sha256sum -c verification/records/zakharov-threshold.sha256` before following its [replay guide](../preprints/zakharov/threshold-2026-12-16/REPLAY.md).

The [upper bounds of 123 and 33](../preprints/zakharov/endpoint-2026-12-16/) use 572 project modules, 479 matched to the preceding replay and 93 checked separately. [Archive checksum](records/zakharov-endpoint.sha256) · [Replay instructions](../preprints/zakharov/endpoint-2026-12-16/REPLAY.md)

### Additional tests and prior bounds

[The sharp limit of local selection tests](../preprints/hollow-selection/2026-12-15/REPLAY.md) · 13 modules in the kernel replay. [Archive checksum](records/hollow-selection.sha256)

The [bounded tests supplement](../preprints/zakharov/bounded-tests-2026-12-15/) has its own [source archive](../preprints/zakharov/bounded-tests-2026-12-15/reproduction.zip), [replay](../preprints/zakharov/bounded-tests-2026-12-15/REPLAY.md) and checksums. Run `sha256sum -c verification/records/zakharov-bounded-tests.sha256` from the repository root.

The [ideal tests](../preprints/zakharov/ideal-tests-2026-12-15/) combine both proofs in one [506-module archive](../preprints/zakharov/ideal-tests-2026-12-15/reproduction.zip). Run `sha256sum -c verification/records/zakharov-ideal-tests.sha256` before following the [replay instructions](../preprints/zakharov/ideal-tests-2026-12-15/REPLAY.md).

The [eleven-size comparison](../preprints/zakharov/axes-2026-12-15/) includes 535 modules. Check `sha256sum -c verification/records/zakharov-axes.sha256` and follow the [replay instructions](../preprints/zakharov/axes-2026-12-15/REPLAY.md). The previous kernel replay and the additional pass have disjoint inventories.

The [rigidity supplement](../preprints/zakharov/rigidity-2026-12-15/) has 544 modules. Run `sha256sum -c verification/records/zakharov-rigidity.sha256` before extracting its [replay package](../preprints/zakharov/rigidity-2026-12-15/REPLAY.md).

The [five-point bound](../preprints/zakharov/kernel-2026-12-15/) uses 558 modules across four disjoint kernel inventories. Run `sha256sum -c verification/records/zakharov-kernel.sha256` and follow the [replay guide](../preprints/zakharov/kernel-2026-12-15/REPLAY.md).

The [composite-modulus study](../preprints/zakharov/moduli-2026-12-15/) has 581 modules. Verify `sha256sum -c verification/records/zakharov-moduli.sha256` before following its [replay guide](../preprints/zakharov/moduli-2026-12-15/REPLAY.md).

The [finite reading study](../preprints/zakharov/transport-2026-12-15/) has 635 modules. Verify `sha256sum -c verification/records/zakharov-transport.sha256` before following its [replay guide](../preprints/zakharov/transport-2026-12-15/REPLAY.md).

The [upper bound of 124](../preprints/zakharov/two-2026-12-16/) has 424 modules. Verify the [archive checksum](records/zakharov-two.sha256) and follow the [replay instructions](../preprints/zakharov/two-2026-12-16/REPLAY.md).

The [private point bound](../preprints/zakharov/three-2026-12-16/) adds 24 modules to 414 previously replayed dependencies. Verify the [archive checksum](records/zakharov-three.sha256) and follow the [replay instructions](../preprints/zakharov/three-2026-12-16/REPLAY.md).

The [one-exception theorem](../preprints/zakharov/interior-2026-12-16/) checks 41 additional modules after matching all 438 dependencies of the private point bound. [Archive checksum](records/zakharov-interior.sha256) · [Replay instructions](../preprints/zakharov/interior-2026-12-16/REPLAY.md)

[The ternary cap classification](../preprints/zakharov/cap-2026-12-16/) includes a fast [eight-layout check](../preprints/zakharov/cap-2026-12-16/distinctions.py), a [full computational replay](../preprints/zakharov/cap-2026-12-16/replay.sh) and the [archive checksum](records/zakharov-cap.sha256). No Lean build is required.

[Simultaneous lattice reflections](../preprints/zakharov/reflections-2026-12-16/) · 535 project modules, including 52 ternary modules with 179 kernel-only checks. The [replay guide](../preprints/zakharov/reflections-2026-12-16/REPLAY.md) separates the geometric assumptions and finite calculations from the formal proofs. [Archive checksum](records/zakharov-reflections.sha256) · [File checksums](../preprints/zakharov/reflections-2026-12-16/SHA256SUMS)

The [residue test](../preprints/zakharov/endpoint-2026-12-16/congruences/) matches 483 modules to the interval proof and checks five additional modules. [Archive checksum](records/zakharov-congruences.sha256) · [Replay instructions](../preprints/zakharov/endpoint-2026-12-16/congruences/REPLAY.md)

The [cubic separation theorem](../preprints/zakharov/ratio-2026-12-16/) has 19 modules. Check the [archive checksum](records/zakharov-ratio.sha256) before following the [instructions](../preprints/zakharov/ratio-2026-12-16/#verification).

The [interval proof](../preprints/zakharov/lattice-2026-12-16/) uses 405 modules. Run `sha256sum -c verification/records/zakharov-lattice.sha256` before following the [replay instructions](../preprints/zakharov/lattice-2026-12-16/REPLAY.md).

The [direct descent study](../preprints/zakharov/descent-2026-12-15/) has 652 modules. Verify `sha256sum -c verification/records/zakharov-descent.sha256` before following its [replay guide](../preprints/zakharov/descent-2026-12-15/REPLAY.md).

### Qualitative stabilization

Check the [standalone archive](../preprints/zakharov/2026-12-15/reproduction.zip) before extraction with the following command.

```bash
sha256sum -c verification/records/zakharov-five.sha256
```

The [replay guide](../preprints/zakharov/2026-12-15/REPLAY.md) separates the fixed source inventory, Lean compilation, kernel replay and optional certificate regeneration. The [final theorem](../preprints/zakharov/2026-12-15/lean/TetraStereo/Combinatorics/FiveStable.lean) gives the dimension-five equality for all sufficiently large primes.

## Empty lattice simplices

The [reproduction guide](../preprints/empty-simplices/2026-12-15/REPLAY.md) covers the two counting functions, the capacity experiments and a fresh 51-module Lean replay. Verify the [standalone archive](../preprints/empty-simplices/2026-12-15/reproduction.zip) with the following command from the repository root.

```sh
sha256sum -c verification/records/empty-simplices.sha256
```

The [audit](../preprints/empty-simplices/2026-12-15/AUDIT.md) distinguishes unconditional results, formal arithmetic under explicit hypotheses and written arguments.

<a name="study-packages"></a>

## Check a study from families 012–019

1. Choose a family in the [proof register](../formalizations/). The family’s own `stereolib_commit` pins the study, the distributed ZIP, the entry point and the selected declaration files.
2. Open the entry file in that revision and match it to `entry.sha256`. Count only lines beginning with `assert_kernel_only ` when comparing with `entry.assertions`. These counts exclude imported files. A selected declaration can be checked in a dependency.
3. Compare the downloaded ZIP with [the eight distribution checksums](records/geometry-packages.sha256). Inspect `verification/focused-build.log` and `verification/focused-build.plan` in the package. The entry files contain 777 assertion lines across eight runs. Shared modules can appear in several runs. The original logs include warnings about locally changed dependency checkouts.
4. Use `development_archive_sha256` only with the original development ZIP. The distributed archives have been prepared separately. Family 017 uses the version that includes the hydrogen exchange replay.

## Check a molecular shape after rounding

Run from the collection root. The script uses only the standard library.

```sh
python3 -B verification/rounded_shape.py | cmp - verification/data/rounded-shape.txt
```

[Family 008](../families/008/) gives the six edge lengths and the precise uncertainty model. The script constructs two 96-carbon point sets from the equations in the [study](../preprints/fiber/9419aa0.pdf). It bounds each distance using integer intervals. All six target lengths are different, so the order of corners is unique for any matching set. The first paper example corresponds to the second 24-step recording. We also checked the counts separately against the archived SDF coordinates in [shape-fiber.zip](../preprints/fiber/).

## Reproduce the geometry examples

From the same directory on Linux, reproduce five data files in a fresh location. These scripts perform finite checks using Python alone.

```sh
set -eu
out=$(mktemp -d)
src=formalizations/lean
python3 -B "$src/tools/export_cyclotetradecane.py" --out "$out"
python3 -B "$src/validation/ring-chronology/check_hexagon_cages.py" --examples "$out/examples" > "$out/cages.json"
python3 -B "$src/validation/ring-chronology/check_hexagon_turns.py" > "$out/turns.json"
for file in cages.json turns.json cyclotetradecane.json cyclotetradecane.xyz cyclotetradecane.sdf
do
  cmp "verification/data/$file" "$out/$file"
done
```

The [cage report](data/cages.json) includes 96 relabelings and the counts 0, 2, 4, 4, 4, 2. The [coordinate file](data/cyclotetradecane.json) stores exact integer triples in units of pm/√3. Use it for distance checks. The XYZ and SDF versions contain rounded coordinates.

## Read the Lean evidence

[Source register](../formalizations/README.md) · [The 157 local entry assertions](../formalizations/endpoints.csv) · [Source inventory](records/origin.csv)

The two archived geometry logs describe earlier focused runs on Lean 4.28.0 with cached dependencies, a 4 GiB aggregate memory limit and swap disabled for the build scope. Lake warned of local changes in dependency checkouts. Original filenames and module imports are preserved. Logs abbreviate the original project directory. Assertions count checks in two entry files. A correct axiom check still requires reading the statement to understand its assumptions.

For a tracked Git checkout, inspect each plan separately from the collection root. The following commands only print plans. They should select 98 and 134 project modules respectively.

```sh
cd formalizations/lean
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.HexagonCageResults
python3 -B tools/build_lean_project_bounded.py --check --module TetraStereo.Combinatorics.UniversalResults
```

The geometry extract contains 193 project modules. Ten arithmetic files, [four binary ring files](../formalizations/twelve-cell/) and [ten coordinate files](../formalizations/twelve-cell/coordinates.md) bring the local tree to 217. The binary endpoint selects five modules. The [coordinate replay](../formalizations/twelve-cell/coordinates.md#replay) selects 15 including the shared kernel assertion command. The arithmetic replay stages its separate 28-module plan from the local sources and the gauge archive. The earlier cage log counted a smaller source tree. The helper reads the Git index, so plan inspection requires a checkout. The original Lakefile refers to unrelated targets outside this extract. Never run an umbrella build. Any actual compilation requires the bounded helper, a single reviewed module and an enforced aggregate memory limit covering every descendant. See [Stereolib's build rules](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/BUILDING.md). The two geometry logs are preserved records. The empty-simplex study above has a separate fresh run.

## Source boundaries

| Original development archive | SHA-256 before extraction |
|---|---|
| `cage-proofs.zip` | `c76d28c5d61e614210e3e3cb9ed4f317d31c588fa05d9807361e5c152fd7a73a` |
| `universal-geometry.zip` | `82bfabbb5d8abee506d358f9b9bfb6ec00025250500dd18859372d2a399710b0` |

These identify the source archives, which are retained separately. The included subset has [its own inventory](records/origin.csv). The geometry note has been adapted for navigation, and shared sources appear once. The [history](../HISTORY.md) identifies the scope of the replay and unfinished work.
