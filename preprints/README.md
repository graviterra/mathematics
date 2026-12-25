# Papers and data

[Research highlights](../README.md#research-highlights) · [Lean index](../formalizations/THEOREMS.md) · [Reproduction guides](../verification/) · [Evidence and citations](../CITATION.md) · [Edition history](../HISTORY.md)

| Subject | Start with |
|---|---|
| [Lattices and zero sums](#lattices-and-zero-sums) | [Averkov’s volume bound](averkov/2026-12-20/) · [Prime cutoff](zakharov/threshold-2026-12-16/) · [Vertex bounds](zakharov/endpoint-2026-12-16/) · [Empty simplices](empty-simplices/2026-12-15/) |
| [Reconstruction](#reconstruction) | [Closure rigidity](closure-rigidity/2026-12-25/) · [Exact integer delay](integer-delay/2026-12-23/) · [Mechanical refocusing](mechanical-refocusing/2026-12-22/) · [Independent composition](reconstruction/2026-12-22/) · [Reversible moves](reversible-reconstruction/2026-12-18/) · [Prime rings](ring-order/2026-12-21/) · [Binary rings](ring-order/2026-12-16/) · [Prime periods](ring-witnesses/2026-12-16/) |
| [Probability](#probability) | [Split Langevin dynamics](split-langevin/2026-12-22/) · [Gaussian filtrations](gaussian-flags/) · [Exact independence](gaussian-flags/rational-approximation/) |
| [Spin and resonance](#spin-and-resonance) | [Two rounds versus three](quantum-rounds/2026-12-19/) · [Pauli measurements](clar-readout/2026-12-18/) · [Spin symmetry](spin-return/2026-12-18-v2/) · [Benzene](resonance/2026-12-17/) |
| [Ring geometry and motion](#ring-geometry-and-motion) | [Symmetry and hydroquinone](ring-branching/2026-12-19/) · [Spatial lifts](four-marks/2026-12-16/) · [Four-cycle](ring-readings/2026-12-16/) · [Motion and measurement](#motion-and-measurement) |
| [Constraints and uncertainty](#constraints-and-uncertainty) | [Strict inequalities](closed-search/2026-12-15/) · [Recovery rates](uncertainty-exponents/2026-12-15/) · [Triene circuits](triene-circuits/2026-12-15/) |
| [Arithmetic](#arithmetic) | [Family 020](../families/020/) · [Note index](arithmetic/notes/NOTE_INDEX.md) |

**Archives** · [Manuscript editions](#manuscript-editions-and-evidence) · [Original Stereolib library](#stereolib-library) · [Table of 91 Stereolib entries](library.csv)

<!-- Add a dated study under its subject. Link the paper, its scope, proof sources and replay, and keep earlier editions accessible. Include an interactive example when available. -->

## Lattices and zero sums

### Averkov’s Conjecture 8

Among full-dimensional hollow lattice polytopes maximal under inclusion, the largest normalized volume in dimension $d\ge 1$ is $(s_d-1)^2$, where $s_d$ denotes term $d$ of the Sylvester sequence. The maximizing simplex is unique up to affine lattice equivalence. The [paper](averkov/2026-12-20/Averkov.pdf) also establishes the sharp threshold for a hollow projection of codimension one.

[**Result and assumptions**](averkov/2026-12-20/) · [Hexagon 2612.05094](https://hexagonmath.org/2612.05094) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000095&version=1) · [Lean statement](averkov/2026-12-20/lean/TetraStereo/HollowLiteral.lean#L99) · [Verification](averkov/2026-12-20/lean/verification/) · [Replay archive](averkov/2026-12-20/lean-replay.zip)

### Zakharov’s conjecture in dimension six

[One exceptional direction](zakharov/six-2026-12-18/) · [Proof guide](zakharov/six-2026-12-18/docs/papers/zakharov-descent/) · [Lean results and open steps](zakharov/six-2026-12-18/docs/papers/zakharov-descent/FORMALIZATION.md) · [Reproduction archive](zakharov/six-2026-12-18/reproduction.zip)

A shared linear test can still give a new rational coordinate when one part of the configuration has its own exceptional direction. Lean verifies the replacement criterion and reduces stabilization to ruling out a critical array of size *L*(6) + 1. That last step remains open.

### Zakharov’s Conjecture 1.6 in dimension five

[An explicit prime cutoff](zakharov/threshold-2026-12-16/) · [Proof guide](zakharov/threshold-2026-12-16/PROOF.md) · [Replay](zakharov/threshold-2026-12-16/REPLAY.md) · [Complete archive](zakharov/threshold-2026-12-16/reproduction.zip) · [Both inequalities in Lean](zakharov/threshold-2026-12-16/lean/TetraStereo/Combinatorics/ShortExactResult.lean#L103)

For every prime *p* > T(106), the largest possible size of a set in five dimensions with only constant zero sums of length *p* equals the largest vertex count of a hollow rational polytope in dimension at most five. The key step proves that [local success can be realized globally](zakharov/threshold-2026-12-16/#why-local-information-suffices) on the same number of labels under the stated entry bound. At *p* > T(630) the replacement works with unrestricted coordinates in every finite extension.

[Result and definitions](zakharov/2026-12-15/) · [Spatial and projection arguments](zakharov/2026-12-15/zakharov/CLOSURE.md) · [Lean proof](zakharov/2026-12-15/lean/TetraStereo/Combinatorics/FiveStable.lean) · [Reproduction archive](zakharov/2026-12-15/reproduction.zip) · [Eight named results](../formalizations/THEOREMS.md#zakharovs-conjecture-in-dimension-five) · [Qualitative replay](zakharov/2026-12-15/REPLAY.md)

The earlier qualitative proof establishes eventual equality. The numerical value of the maximum remains open.

The [kernel-checked interval](zakharov/endpoint-2026-12-16/) remains 42 ≤ *L*(5) ≤ 123. The proposed upper bounds of [121 in dimension five](zakharov/reflections-2026-12-16/proof/BOUND121.md) and [31 in dimension four](zakharov/reflections-2026-12-16/frontier/THIRTYONE.md) rely on written geometry and finite calculations.

The proof of the upper bound of 123 uses a [quadratic separation test](zakharov/endpoint-2026-12-16/lean/TetraStereo/Combinatorics/SilentResult.lean#L15) and a [parity count](zakharov/endpoint-2026-12-16/lean/TetraStereo/Combinatorics/LowBudget.lean#L77) in different cases. The earlier [bound of 124](zakharov/two-2026-12-16/lean/TetraStereo/Combinatorics/TwoBound.lean#L73) follows the approach of [Wu and Peng, §4](https://doi.org/10.5281/zenodo.25068162). For dimension four, [Peng and Wu](https://doi.org/10.5281/zenodo.25066650) report an upper bound of 32.

With coordinates restricted to −1, 0 and 1, the empty-simplex subset test lowers the maximum from 45 to 42 among sets avoiding triples with integral centroid. This finite classification leaves the unrestricted maximum open.

[Why 45 points become 42](zakharov/cap-2026-12-16/) · [Six affine types](zakharov/cap-2026-12-16/distinctions.py) · [Ternary cap replay](zakharov/cap-2026-12-16/reproduction.zip) · [Eight layouts](zakharov/cap-2026-12-16/layouts.txt) · [Limits of the extension test](zakharov/cap-2026-12-16/EXTENSIONS.md)

[Counting vertices in dimensions four and five](zakharov/reflections-2026-12-16/) · [Proposed reduction at 121](zakharov/reflections-2026-12-16/reflections/) · [Lean reflection theorem](zakharov/reflections-2026-12-16/lean/TetraStereo/Combinatorics/TernaryJoint.lean#L50) · [Replay](zakharov/reflections-2026-12-16/REPLAY.md) · [Complete archive](zakharov/reflections-2026-12-16/reproduction.zip) · [Excluded arrangement](zakharov/reflections-2026-12-16/reflections/TETRA.md)

#### Related tests and earlier bounds

[Can a 43rd point fit?](zakharov/bounded-tests-2026-12-15/) · [Finite catalogue and exceptional primes](zakharov/bounded-tests-2026-12-15/PROOF.md) · [Reproduction archive](zakharov/bounded-tests-2026-12-15/reproduction.zip)

A companion proof bounds the number and size of tests in a single certificate. For a full-dimensional unit configuration, every exceptional prime divides a nonzero simplex determinant.

[Changing fields at size 43](zakharov/ideal-tests-2026-12-15/) · [Replay](zakharov/ideal-tests-2026-12-15/REPLAY.md) · [Complete source archive](zakharov/ideal-tests-2026-12-15/reproduction.zip)

The same catalogue admits a solution over the complex numbers exactly when it admits one over the rationals. This gives an integer criterion for the maximum and a way to test individual prime fields. The integer at size 43 has yet to be evaluated. [Sufficient threshold](zakharov/ideal-tests-2026-12-15/#a-formula-for-a-sufficient-threshold)

[Eleven remaining sizes](zakharov/axes-2026-12-15/) · [Replay](zakharov/axes-2026-12-15/REPLAY.md) · [Complete source archive](zakharov/axes-2026-12-15/reproduction.zip)

For primes above 2<sup>1,048,576</sup> the maxima agree through dimension four. In dimension five, the size tests agree outside 43 through 53 and the first comparison bounds the gap by six. The explicit equality above uses the larger cutoff T(106).

[Rigidity at a gap of six](zakharov/rigidity-2026-12-15/) · [Replay](zakharov/rigidity-2026-12-15/REPLAY.md) · [Complete source archive](zakharov/rigidity-2026-12-15/reproduction.zip)

A gap of six above the cutoff would force exactly 42 and 48 as the two answers. The geometric restriction on the larger configuration uses the same transverse coordinates on all twelve three-site lines. The upward and downward implications concern different primes.

[Twelve lines rule out a six-point gap](zakharov/kernel-2026-12-15/) · [Replay](zakharov/kernel-2026-12-15/REPLAY.md) · [Complete source archive](zakharov/kernel-2026-12-15/reproduction.zip)

The maxima differ by at most five above the same cutoff. The 48-point chart would transfer to every sufficiently large prime and to the lattice problem, ruling out 42 as the other answer.

[One set of integer points for many moduli](zakharov/moduli-2026-12-15/) · [Replay](zakharov/moduli-2026-12-15/REPLAY.md) · [Complete source archive](zakharov/moduli-2026-12-15/reproduction.zip)

A fixed integer configuration eventually fails exactly on multiples of a finite list of divisors. This gives a common maximizer when the prime factors are sufficiently large. The numerical theorem compares any two eligible answers, including at composite moduli. [Six-point example](zakharov/moduli-2026-12-15/#six-points-that-pass-at-71-and-fail-at-every-larger-length) · [Comparison table](zakharov/moduli-2026-12-15/#where-two-answers-can-still-differ)

[Two zero-sum tests in one finite field](zakharov/transport-2026-12-15/) · [Proof guide](zakharov/transport-2026-12-15/PROOF.md) · [Replay](zakharov/transport-2026-12-15/REPLAY.md) · [Complete archive](zakharov/transport-2026-12-15/reproduction.zip)

Local and global prime-valued affine readings give the two maxima in a single finite field. An explicit threshold excludes upward exceptions. The finite test at 43 uses at most 89 free coordinate values. The numerical answer remains open. [Numerical criterion](zakharov/transport-2026-12-15/#what-is-now-numerical) · [Lean theorem](zakharov/transport-2026-12-15/lean/TetraStereo/Combinatorics/ShortTransportResult.lean#L35)

[Direct descent in dimension five](zakharov/descent-2026-12-15/) · [Proof guide](zakharov/descent-2026-12-15/PROOF.md) · [Replay](zakharov/descent-2026-12-15/REPLAY.md) · [Complete archive](zakharov/descent-2026-12-15/reproduction.zip)

Four independent prime-valued readings suffice for descent. With three fixed readings, failure requires four distinct directions and a cross-ratio outside the prime field. The [explicit cutoff proof](zakharov/threshold-2026-12-16/) completes the geometric exclusion.

### Empty lattice simplices · 15 December 2026

[**Cyclicity ranks of empty lattice simplices and their dilations**](empty-simplices/2026-12-15/manuscript.pdf) · [Study guide](empty-simplices/2026-12-15/) · [Editable source](empty-simplices/2026-12-15/manuscript.tex) · [Reproduction ZIP](empty-simplices/2026-12-15/reproduction.zip) · [Audit](empty-simplices/2026-12-15/AUDIT.md)

This standalone draft develops [family 001](../families/001/). Its 51-module Lean proof package, four coordinate examples and separate checks for the leading coefficient accompany the paper. The 91-entry snapshot below remains fixed. [Exact coordinates](empty-simplices/2026-12-15/data/coordinates.json) · [Classification](empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean#L41) · [Sixth dilation test](empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean#L56) · [Replay](empty-simplices/2026-12-15/REPLAY.md)

### How many labels must a zero-sum test inspect? · 15 December 2026

For every odd prime <i>p</i>, all groups of at most <i>p</i> − 1 labels can pass, even with arbitrary prime-power counting precision, while every global selection fails. Testing unions of up to <i>p</i> labels guarantees that every selection works. [Result and scope](hollow-selection/2026-12-15/) · [Replay](hollow-selection/2026-12-15/REPLAY.md) · [Download](hollow-selection/2026-12-15/reproduction.zip)

## Reconstruction

### When does one observation determine every future experiment? · 25 December 2026

If all additive realizations of one observation agree through two copies, then every finite budget is determined, even for Pareto rankings. Fixing strict individual orders can still allow any sufficiently late first win. [Paper](closure-rigidity/2026-12-25/article.pdf) · [Proofs and scope](closure-rigidity/2026-12-25/) · [Prior work](closure-rigidity/2026-12-25/PRIORITY.md)

### The exact integer delay under pairwise exclusions · 23 December 2026

[Paper and proof guide](integer-delay/2026-12-23/) · [Hexagon 2612.06621v1](https://hexagonmath.org/2612.06621v1) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000173&version=1) · [Lean project](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3) · [Checksums](../verification/records/integer-delay.sha256)

How many probes must a word contain to score positively on every row when all short words fail on each specified pair? The exact minimum is the least total weight of increasing paths over row orders. For three rows with every pair excluded through length three, the answer is 13. See [how the equality relates to Paper 5](reconstruction/2026-12-22/DELAY.md).

### Mechanical refocusing and the forces a ring can hide · 22 December 2026

[Paper and proof guide](mechanical-refocusing/2026-12-22/) · [Hexagon 2612.06111v1](https://hexagonmath.org/2612.06111v1) · [PDF](https://hexagonmath.org/pdf/2612.06111v1) · [TeX with figures](mechanical-refocusing/2026-12-22/refocusing-hexagon.zip) · [Lean study](mechanical-refocusing/2026-12-22/refocusing-lean.zip) · [Palomar v1 · graph rank](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000176&version=1)

For smoothed central springs with a symmetric linear background, the sharp derivative order is $4r+3$ when each reference pair has at most $r\ge 1$ active smoothing scales and the rival may have any finite number. The [Lean theorem](https://github.com/graviterra/mathematics/blob/6016201bbfcf3d09fe17473037be01ce8abfa77d/TetraStereo/Rank.lean#L24) registered with Palomar concerns the separate generic rank test on connected simple graphs.

### Reconstruction under independent composition · 23 December 2026

[**Six research papers**](reconstruction/2026-12-22/) Three Gaussian papers study scalar exchange, fractional prediction and one extra subspace. The finite papers treat convex closure, weighted delay and tensor recovery. See the [smooth threshold of 29](reconstruction/2026-12-22/SMOOTH.md), [simultaneous bounds on arbitrary graphs](reconstruction/2026-12-22/DELAY.md) and [734 compared declarations](reconstruction/2026-12-22/palomar/).

### Universal reconstruction of finite systems of reversible moves · 16 December 2026

[**Revised 18 December**](reversible-reconstruction/2026-12-18/) · Michael Reale, Ph.D. · Graviterra · [Lean 4.37.1 proof](https://github.com/graviterra/mathematics/tree/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e) · [Hexagon 2612.04501](https://hexagonmath.org/2612.04501) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000304&version=1) · [Palomar archive](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-19-000304-v1%2Ff506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e) · [Local replay](https://github.com/graviterra/mathematics/blob/f506b0b5c69a2ce70b2ea6345bb8c83ef7c8000e/VERIFICATION.md)

[**Read the 15-page manuscript**](reversible-reconstruction/2026-12-18/reversible-reconstruction.pdf) · [Reconstruction theorem](reversible-reconstruction/2026-12-16/#2-the-reconstruction-theorem) · [Ring closure](reversible-reconstruction/2026-12-16/#9-application-to-finite-ring-constraints) · [TeX source](reversible-reconstruction/2026-12-18/reversible-reconstruction-hexagon.zip) · [Original archive](reversible-reconstruction/2026-12-16/reproduction.zip) · [Edition checksums](reversible-reconstruction/2026-12-18/SHA256SUMS)

Two different systems can agree on every walk tested separately. Count how many starts return on all walks of a test together. Through 8,597 states, agreement on all tests of at most five walks forces a single relabeling of the states. [Proof map and executable example](reversible-reconstruction/2026-12-16/verification.md)

[Why the bound improves](reversible-reconstruction/2026-12-16/#53-a-group-constraint-beyond-the-polynomial-optimum) · [Ring diagram](reversible-reconstruction/2026-12-16/block.svg) · [Degree-three construction](reversible-reconstruction/2026-12-16/#91-reconstruction-using-rings-of-degree-at-most-three) · [Lean corollary](reversible-reconstruction/2026-12-16/lean/TetraStereo/Combinatorics/UniversalMolPortDoubling.lean#L27)

### Twelve offsets determine a binary ring of prime length · 21 December 2026

Michael J Reale, Ph.D. and ChatGPT Astra · Graviterra · [**Research draft**](ring-order/2026-12-21/) · [PDF](ring-order/2026-12-21/prime-rings.pdf) · [Lean replay](ring-order/2026-12-21/REPLAY.md)

Twelve offsets suffice at every prime. Four fail at infinitely many primes. For prime lengths above twenty, a single two-site reading and the tables on distinct ten- and twelve-site sets suffice. [Ten offsets](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawRingProof.lean) suffice with a nonzero primitive pair coefficient. [Six offsets](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawRingSix.lean) suffice under the symmetry and coset Fourier hypotheses. The universal six-site bound remains open.

### How many sites determine a ring? · 16 December 2026

[Three related studies](ring-order/2026-12-16/) connect [four-site recovery](ring-order/2026-12-16/four-site-recovery/), [unbounded order](ring-order/2026-12-16/ring-measurement-hierarchy/) and an [exact polynomial law](ring-order/2026-12-16/ring-order-law.pdf). [Lean theorem](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawPolynomial.lean#L69) · [Archive](ring-order/2026-12-16/reproduction.zip) · [Checksums](../verification/records/ring-order.sha256)

The smallest sufficient orders at lengths 3, 7 and 11 are 2, 4 and 6. At length 11, [two patterns](ring-order/2026-12-16/eleven.svg) agree at order four but [separate at order six](ring-order/2026-12-16/four-site-recovery/ELEVEN.md).

The [direction and growth supplement](ring-order/2026-12-16/direction/) proves six-site recovery under a symmetry condition and bounds how quickly a declining contribution can fall. Its [29-site example](ring-order/2026-12-16/direction/TURN.md) reaches its minimum after one step. [Lean results](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawXResults.lean) · [490-module archive](ring-order/2026-12-16/direction/reproduction.zip) · [Checksum](../verification/records/ring-order-direction.sha256)

The [quadratic test](ring-order/2026-12-16/rooted/), [table-only decoder](ring-order/2026-12-16/decoder/) and [return theorem](ring-order/2026-12-16/return/) connect reconstruction to a sequence that can initially decrease and later grow. The [finite audit](ring-order/2026-12-16/decoder/FINITE.md) checks sufficient conditions at 17, 19, 23, 29 and 31 outside Lean. Universal six-site recovery at prime lengths remains open. [Return examples](ring-order/2026-12-16/return/EXAMPLES.md) · [Return archive](ring-order/2026-12-16/return/reproduction.zip)

The [selector supplement](ring-order/2026-12-16/selector/) characterizes selector failure at every length. At safe primes p ≥ 7, exactly 6p + 2 labeled words have that obstruction. Six sites per reading suffice even for those words. [Phase criterion](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawQBoundary.lean#L20) · [Centered symmetry](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawQDilation.lean#L51) · [Exact count](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawQCensus.lean#L27) · [392-module archive](ring-order/2026-12-16/selector/reproduction.zip)

The [prime supplement](ring-order/2026-12-16/prime/) proves the earlier 18-site bound for all primes, classifies the exact rational channel threshold and gives a word-dependent eight-site criterion. [31-site example](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawPExample.lean) · [350-module archive](ring-order/2026-12-16/prime/reproduction.zip)

At length 31, [twelve sites suffice for every word and six for the certified example](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawQResults.lean#L16).

The [Fourier supplement](ring-order/2026-12-16/fourier/) closes the growth bound for every length. It proves a common-shift theorem even when Fourier coefficients vanish. [Lean source](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawFUpper.lean) · [Family theorem](ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawFUpper.lean#L25) · [314-module archive](ring-order/2026-12-16/fourier/reproduction.zip)

### Three counts recover the prime period of a damaged ring · 16 December 2026

Three fixed pooled observations recover the original prime period of a binary 210-site ring after up to 29 flips. Lean verifies that [steps 1, 5 and 119 suffice](ring-witnesses/2026-12-16/lean/TetraStereo/Combinatorics/LeapTrioResults.lean#L44). A [finite certificate](ring-witnesses/2026-12-16/pairs/) rules out every fixed pair of steps. [Research note](ring-witnesses/2026-12-16/) · [Proof](ring-witnesses/2026-12-16/PROOF.md) · [Replay](ring-witnesses/2026-12-16/REPLAY.md) · [Download](ring-witnesses/2026-12-16/reproduction.zip)

### What a ring measurement preserves · 16 December 2026

[15 studies](ring-observations/2026-12-16/) connect common orientations, joint motion and the limits of pooled readings. [Larger rings](ring-observations/2026-12-16/four-counts/) · [Hinged chains](ring-observations/2026-12-16/moving-rates/) · [Checksums](../verification/records/ring-observations.sha256)

On 1,470 sites two damaged patterns with different original prime periods agree on every pooled count. A four-site test gives 4,518 and 4,590. [Paper](ring-observations/2026-12-16/four-counts/four-counts.pdf) · [Lean statement](ring-observations/2026-12-16/lean/TetraStereo/Combinatorics/UniversalRecoverFourSites.lean#L29) · [Eight-ring example](ring-observations/2026-12-16/fiber-connected/)

## Probability

### Launch information and Brownian switching · 22 December 2026

Hexagon published version 2 of both papers on 23 December 2026.

| Manuscript | Hexagon | Palomar registrations |
|---|---|---|
| A statistical phase transition in split Langevin molecular dynamics | [2612.06161v2](https://hexagonmath.org/2612.06161v2) | [Exact launch](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1) · [Two noise scales](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) |
| Brownian switching in split Langevin dynamics | [2612.06164v2](https://hexagonmath.org/2612.06164v2) | [Switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) · [Prediction](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) · [Inverse readings](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000014&version=1) |

[Revised papers and proof supplement](split-langevin/2026-12-22/revision-2/) · [Lean coverage](split-langevin/2026-12-22/revision-2/claims.md) · [Lean sources and replay](split-langevin/2026-12-22/revision-2/observation-lean.zip) · [Original reproduction archive](split-langevin/2026-12-22/reproduction.zip)

What happens when a simulation halves its displacement noise? The [main paper](split-langevin/2026-12-22/revision-2/launch-transition.pdf) finds a limiting information gain of one or four with equal probability for schedules satisfying the stated invariance principle. The [companion](split-langevin/2026-12-22/revision-2/brownian-switching.pdf) relates the cost of stopping to Brownian range growth. At completion each additional retained turn removes four fifths of the remaining excess prediction risk. The [supplement](split-langevin/2026-12-22/switch-proofs.pdf) derives the switching law and constructs two schedules with identical visited heights and different gains.

### Gaussian filtrations and independence · 20 December 2026

[**One geometry for overlapping observations**](gaussian-flags/product-paths/) You observe a coin and a dial. I observe the same dial and a switch. Our readings must agree about which dial we share. Lean constructs a single geometry for equal-cell paths across all finite supports from one signed table and coding clock. [Disjoint paths add](gaussian-flags/product-paths/lean/TetraStereo/Combinatorics/ScopeGlobal.lean#L17) and [independence is exact](gaussian-flags/product-paths/lean/TetraStereo/Combinatorics/ScopeIndependent.lean#L40). [Scope and remaining assumptions](gaussian-flags/product-paths/#what-remains)

[**What survives four copies?**](gaussian-flags/replication/) Two observers forget different parts of the same experiment first. Give both observers the same four independent copies. For each observer, add the readings and divide by two. [Every matrix test](gaussian-flags/replication/lean/TetraStereo/Combinatorics/LossAlphabetReplication.lean#L27) in the formalized language keeps its rank, even for expressions mixing several blocks. Lean proves this for any positive copy count given the signed table. [The global replication theorem](gaussian-flags/product-paths/lean/TetraStereo/Combinatorics/ScopeReplication.lean#L30) compares the corresponding product paths.

[**A reading for every finite equal-cell path**](gaussian-flags/finite-paths/) How much changes if you remember a dial setting one unit longer? For three settings the squared distance is log₂ 3. For a coin it is 1. Given the signed table, Lean constructs readings on arbitrary finite nonempty alphabets, proves [coding independence](gaussian-flags/finite-paths/lean/TetraStereo/Combinatorics/LossGridIntrinsic.lean#L67) for fixed clock and placement, and verifies the metric and addition laws within a common refinement chain. Disjoint bit supports retain [exact rank products](gaussian-flags/finite-paths/lean/TetraStereo/Combinatorics/LossGridBlocks.lean#L51). The external input and the unequal-cell case remain open.

[**Different finite maps, one Gaussian reading**](gaussian-flags/bit-stability/) The two coin flips yield exactly the same limiting reading even though their finite maps always differ. Lean derives [a dimension-independent error bound](gaussian-flags/bit-stability/lean/TetraStereo/Combinatorics/StableReadings.lean#L14) from the signed table and proves [agreement on finite products](gaussian-flags/bit-stability/lean/TetraStereo/Combinatorics/StableReadings.lean#L30) for schedules with bounded original and translated energies. The external starting model remains open.

[**A six-way choice and two ways to flip it**](gaussian-flags/alphabet-routes/) A coin and a dial give six outcomes. After binary encoding, the local and global coin flips differ at every stage, yet their agreement tends to one. [Lean proves both statements together](gaussian-flags/alphabet-routes/lean/TetraStereo/Combinatorics/RadixSix.lean#L65). The construction also gives exact composition of changes of presentation for arbitrary finite alphabets. The path comparison above covers equal-cell paths on the encoded binary blocks.

[**A continuum of Gaussian readings from countably many bits**](gaussian-flags/rank-limits/) Every trajectory moves by √2 at every step. Every pair of distinct streams eventually holds the same distance. [Exact independence after an arbitrary split](gaussian-flags/rank-limits/#what-survives-an-arbitrary-split) · [Scope](gaussian-flags/rank-limits/#what-remains-open)

[**What survives when the coordinates change?**](gaussian-flags/uniform-paths/) Equal-cell paths on binary cubes, the complete metric closure of generated readings and exact matrix products on changing disjoint supports. [Assumptions and open steps](gaussian-flags/uniform-paths/#remaining-obligations)

[**When two compound readings must be Gaussian**](gaussian-flags/harmonic-witnesses/) A midpoint argument makes copying commute with each bracketed sum, even for readings that share inputs. Includes [finite feasibility from a fixed geometry](gaussian-flags/harmonic-witnesses/#what-supplies-the-table) and a [path variance formula](gaussian-flags/harmonic-witnesses/#a-finite-formula-for-a-path).

[**All primitive signed pairs**](gaussian-flags/signed-selection/) One feasibility premise gives exact independent products, two gate intersections and a Gaussian law for every primitive pair. [Remaining obligations](gaussian-flags/signed-selection/#where-the-existence-proof-stands) · [Combined archive](gaussian-flags/signed-selection/reproduction.zip)

[**When do finite rank tests force a Gaussian pair?**](gaussian-flags/rank-realization/) One joint law per tested pair follows from approximate finite feasibility with finite second moments. [Scope and remaining work](gaussian-flags/rank-realization/#what-remains-in-the-full-construction) · [74 Lean replays](gaussian-flags/rank-realization/evidence/kernel.log) · [Archive](gaussian-flags/rank-realization/reproduction.zip)

[**One gate and two median readings**](gaussian-flags/coherent-uniform/) · [Rank selection](gaussian-flags/coherent-uniform/Selection.md) · [Source dependency](gaussian-flags/coherent-uniform/Consistency.md) · [All alphabets](gaussian-flags/coherent-uniform/Alphabets.md)

[**Median overlap is automatic**](gaussian-flags/automatic-median/) · [Proof](gaussian-flags/automatic-median/Proof.md) · [Checked theorem](gaussian-flags/automatic-median/lean/TetraStereo/Combinatorics/AutomaticMedian.lean)

[**The median criterion**](gaussian-flags/threshold/) · [Hidden copy argument](gaussian-flags/threshold/Median.md) · [Extension and uniqueness](gaussian-flags/threshold/Extension.md) · [Conditional thresholds](gaussian-flags/threshold/Geometry.md) · [Six checked modules](gaussian-flags/threshold/evidence/kernel.log)

[**Seven lines in a finite abelian group**](gaussian-flags/conditional-grid/) · [Sharp packing formula](gaussian-flags/conditional-grid/Packing.md) · [Uniform eight-point construction](gaussian-flags/conditional-grid/Uniform.md) · [Four-bit classification](gaussian-flags/conditional-grid/FourBits.md) · [Seven checked modules](gaussian-flags/conditional-grid/evidence/kernel.log)

[**Seven readings and a sharp two-level limit**](gaussian-flags/optimal-gap/) · [Four comparisons](gaussian-flags/optimal-gap/POLAR.md) · [Rare switches](gaussian-flags/optimal-gap/RARE.md) · [Any number of levels](gaussian-flags/optimal-gap/TILT.md)

For a common two-level law with variable bias, the infimum of the worst error is **½** with exact independence. The general mean bound is **0.0226214**. The unrestricted optimum remains open.

[**A dimension-independent error in seven readings**](gaussian-flags/arithmetic-depth/) · [Proof](gaussian-flags/arithmetic-depth/GAP.md) · [Checked theorem](gaussian-flags/arithmetic-depth/lean/TetraStereo/Combinatorics/FanoGap.lean#L1393) · [Reproduction archive](gaussian-flags/arithmetic-depth/reproduction.zip)

In the finite signed model the mean squared error over 84 elementary positive frame changes exceeds **3/140**. The result holds over the rationals and reals. The infimum of the worst error for unrestricted finite scores remains unknown.

[**Seven readings and the information a sum must hide**](gaussian-flags/four-frames/) · [Entropy bound](gaussian-flags/four-frames/SHIFT12.md) · [Conditional uncertainty](gaussian-flags/four-frames/MATCHING.md) · [Kernel replay](gaussian-flags/four-frames/fresh-replay.log)

[**Seven readings, 29 independent cycles, one equation**](gaussian-flags/one-octagon/) · [The rational example](gaussian-flags/four-directions/) · [The cube bound](gaussian-flags/one-octagon/SQUARES.md) · [Kernel replay](gaussian-flags/one-octagon/fresh-replay.log)

For independent signed rational blocks with fair scores of −1 and +1 and squared weights summing to one, at least one of six comparisons has mean squared error ≥ 1/60.

[**Can averaging erase the error in seven readings?**](gaussian-flags/transport-gap/) · [Bounds for arbitrary real levels](gaussian-flags/transport-gap/PROOF.md) · [Kernel replay](gaussian-flags/transport-gap/fresh-replay.log)

[**A finite test for exact independence**](gaussian-flags/rational-approximation/) · [Lean criterion](gaussian-flags/rational-approximation/lean/TetraStereo/Combinatorics/RationalSplit.lean#L1066) · [Finite criterion](gaussian-flags/rational-approximation/INDEPENDENCE.md) · [Limits on approximation](gaussian-flags/rational-approximation/LIMITS.md) · [Reproduction package](gaussian-flags/rational-approximation/reproduction.zip)

[**Seven Gaussian readings with exact independence**](gaussian-flags/seven-closure/) · [Written proof](gaussian-flags/seven-closure/SEVEN.md) · [Lean theorem](gaussian-flags/seven-closure/lean/TetraStereo/Combinatorics/SevenDistance.lean#L928) · [How the two scales work](gaussian-flags/seven-closure/DIGITS.md) · [Metric midpoint](gaussian-flags/seven-closure/MIDPOINT.md) · [Lean proof map](gaussian-flags/seven-closure/FORMAL.md) · [Reproduction package](gaussian-flags/seven-closure/reproduction.zip)

[**What can two readings tell us about a third?**](gaussian-flags/) · [Two-bit flags](gaussian-flags/absolute-filtration/) · [Independent readings and the geometry of their sums](gaussian-flags/absolute-independence/) · [Archive checksums](../verification/records/gaussian-flags.sha256)

Two constructions agree on every pair of positive readings and differ on triples. Keeping the top quarter of each reading gives a [spread difference of 45/1024](gaussian-flags/absolute-independence/HISTORY.md). A separate theorem identifies the exact covariance condition for adding disjoint experiments once the nested Gaussian laws hold. [Six readings and the seventh](gaussian-flags/nested-geometry/) tests when those laws can hold. See the [finite obstruction](gaussian-flags/nested-geometry/LAYER.md) for the additional hypotheses on finite rational systems.

## Spin and resonance

### One extra round of single-qubit measurements

Two rounds need exponentially many fresh copies for the constructed pair of orthogonal states. Three rounds on one copy succeed with probability above 3/4. A [10-page paper](quantum-rounds/2026-12-19/quantum-rounds.pdf) isolates the measurement problem from the longer Clar preprint and gives a [Lean statement](quantum-rounds/2026-12-19/QuantumRoundSeparation.lean) for both bounds on the same pair.

[**Results and assumptions**](quantum-rounds/2026-12-19/) · [Hexagon 2612.04507](https://hexagonmath.org/2612.04507) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000096&version=1) · [Verification](quantum-rounds/2026-12-19/VERIFICATION.md) · [Lean archive](quantum-rounds/2026-12-19/lean-replay.zip)

### One Pauli pattern reveals what two axes hide

On 50 sites, **128 mutually orthogonal states** can agree on every X/Z experiment. For any finite honeycomb graph with a perfect matching, one fixed X/Y/Z pattern determines every density in the span of the matching singlets. Explore the three solid patches and see how the odds of guessing a hidden sign change with the number of copies.

[**Expanded paper · 83 pages**](clar-readout/2026-12-18/manuscript.pdf) · [Experiment](https://www.graviterra.org/clar-number) · [Results and proof scope](clar-readout/2026-12-18/) · [Prior art](clar-readout/2026-12-18/novelty-audit.md) · [Download ZIP](clar-readout/2026-12-18/reproduction.zip) · [Proof map](clar-readout/2026-12-18/verification.md)

### Clar numbers and spin readout · 17 December 2026

The [expanded paper](clar-readout/2026-12-18/) extends this first edition. On one 50-site graph, **128 mutually orthogonal states** can give identical joint probabilities for every independent choice of X or Z at each site. That is the exact maximum. Require one common axis and even three bond drawings can hide a continuous circle of states. The 28-site example has a two-axis maximum of **16**.

[**Paper · 17 pages**](clar-readout/2026-12-17/manuscript.pdf) · [Results and proof scope](clar-readout/2026-12-17/) · [Lean theorem](clar-readout/2026-12-17/lean/TetraStereo/Combinatorics/UniversalMolClarLaw.lean) · [Download ZIP](clar-readout/2026-12-17/reproduction.zip)

### Resonance in benzene and fused rings · 17 December 2026

[**What is real about resonance?**](resonance/2026-12-17/resonance.pdf) · [Read the argument](resonance/2026-12-17/) · [Lean sources](resonance/2026-12-17/lean/TetraStereo/Combinatorics/) · [Download ZIP](resonance/2026-12-17/reproduction.zip)

Two lists of spin pairings on benzene give the same state, amplitude for amplitude. The six pairings have exactly one independent relation. Restrict the pairs to ring edges and the ambiguity disappears. A separate proof shows why even the pattern of zero amplitudes identifies the active ring-edge pairings of benzo[a]coronene in this model.

### Permutation cycles and ground-state symmetry at a return in total spin

**18 December 2026 · Second edition.** In two runs on the same eight-site ring, a singlet gives way to a triplet and then a singlet returns. Only one run reverses the reflection parity. The decisive exchange between singlets happens while both lie above the triplet.

For any finite spin-½ exchange network, the orders of a labelled family of lattice quotients, the real exchange weights and a finite group action preserving them determine the ground energy and the symmetry representation of the full ground space, including multiplicities. Given three sets of weights with the same site action and a proposed spin, the Lean theorem tests whether that spin returns with changed symmetry. The crossing locations on the ring come from separate exact calculations.

[**Paper · v2**](spin-return/2026-12-18-v2/manuscript.pdf) · [Explore the rings](https://www.graviterra.org/spin-return) · [Proof guide](spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/lattice-reconstruction.md) · [Spin precedents](spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/loop-precedent.md) · [Mathematical precedents](spin-return/2026-12-18-v2/docs/papers/spin-symmetry-return/math-precedent.md) · [Reproduction ZIP](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18-v2/reproduction.zip) · [Package and sources](spin-return/2026-12-18-v2/) · [First edition](spin-return/2026-12-18/manuscript.pdf)

### When the singlet returns in a six-spin magnet

A singlet gives way to a triplet and then a different singlet. We find the exact exchange window for this return, count five independent ground states at its peak and locate a later change that leaves the spin unchanged.

[**Paper · 15 pages**](v6-reentry/2026-12-18/manuscript.pdf) · [Explore the diagram](https://www.graviterra.org/v6-reentry) · [Proof guide](https://github.com/graviterra/stereolib/blob/main/docs/research-notes/v6-reentry.md) · [Reentry precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/reentry-precedent.md) · [Five-state precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/multiplicity-precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-reentry/2026-12-18/reproduction.zip) · [Verification](v6-reentry/2026-12-18/verification.md)

### Four loops and the energy variance of a six-spin singlet

Four different rings describe one singlet. When the twelve exchange strengths vary, **the energy variance equals the squared distance to the nearest choice that keeps this state an eigenstate**. The four alternating sums around the rings give both quantities directly.

[**Paper · 13 pages**](v6-variance/2026-12-17/manuscript.pdf) · [Interactive experiment](https://www.graviterra.org/v6-variance) · [Proof guide](v6-variance/2026-12-17/verification.md) · [Historical precedent](v6-variance/2026-12-17/precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-variance/2026-12-17/reproduction.zip)

## Ring geometry and motion

### The information in failed permutations · 19 December 2026

The most frequent relative permutations among failed trials recover the surviving subgroup. Pooling these within-structure counts recovers the common subgroup. A second result gives the exact coincidence tests needed to recover arbitrary populations and a fixed-length geometric construction that realizes the sharp case.

[Note and proof guide](ring-branching/2026-12-19-counts/) · [Reproduction archive](ring-branching/2026-12-19-counts/reproduction.zip)

### When does an observation keep a symmetry the molecule has lost? · 19 December 2026

A contact map records which pairs lie closer than a chosen cutoff. Can the map stay symmetric when the full table of distances loses every nonidentity symmetry of the bond graph? For arbitrary finite rings with fixed bond lengths, the answer depends on whether one algebraic component of the allowed distance tables permits all the losses together.

In idealized hydroquinone, fixing the bond angles changes the answer at exactly one error radius. Near the symmetric reference, keeping the 2.90 Å contact map symmetric under all independent squared-distance errors up to 0.3127 Å² requires each hydroxyl hydrogen to be closer to both ring carbons adjoining its attachment carbon. Fixed angles conserve the sum of those two squared distances.

[Study and hydroquinone model](ring-branching/2026-12-19/) · [Lean theorems](../formalizations/THEOREMS.md#when-an-observation-keeps-a-lost-symmetry) · [Sources and verification](ring-branching/2026-12-19/reproduction.zip)

### One direction and four marks determine a spatial ring · 16 December 2026

Of 705,432 closed lifts in the [22-edge example](four-marks/2026-12-16/ring.svg), 2,730 avoid unintended intersections. One direction and four marks determine each surviving lift.

[Research paper](four-marks/2026-12-16/four-marks.pdf) · [Try the ring](https://www.graviterra.org/discoveries#four-marks) · [Sources, census and verification](four-marks/2026-12-16/) · [Checksums](../verification/records/four-marks.sha256) · [Text](four-marks/2026-12-16/manuscript.md) · [Build guide](four-marks/2026-12-16/BUILDING.md) · [Source ZIP](four-marks/2026-12-16/reproduction.zip)

### Measuring a four-cycle · 16 December 2026

[**One base for every ring**](ring-readings/2026-12-16/one-base-for-every-ring.pdf) · [**What an optimal reading must forget**](ring-readings/2026-12-16/what-an-optimal-reading-must-forget.pdf) · [Lean proofs and sources](ring-readings/2026-12-16/) · [Download both papers and proofs](ring-readings/2026-12-16/reproduction.zip)

Take four unit rods joined in a loop. Two readings at +1 and −1 recover its shape up to proper motion and the eight ring symmetries. Each reading alone loses information. With one continuous invariant reading, a gain limit of one and error of ±1.5, every optimum must ignore the shorter diagonal. The loss measures ambiguity in sorted squared diagonals.

### Further studies in ring geometry · 15 December 2026

[Eight questions and their evidence](geometry/2026-12-15/) · [223 Lean entry checks](geometry/2026-12-15/ASSERTIONS.md) · [Register as CSV](geometry/2026-12-15/assertions.csv) · [ZIP checksums](../verification/records/geometry-supplement.sha256)

These studies extend the numbered families with examples in handedness, reconstruction, measurement error and inverse design. Each has its own article and portable verification package. [Two decimal precision windows](geometry/2026-12-15/#guard)

### Geometry supplements · 15 December 2026

- [One geometry for every ring](geometry/) gives the general decision theorem, a three-bridge calculation and exact coordinates for a fourteen-carbon ring.
- [When every small set of ring orientations fits](cages/2026-12-15/) expands the six-ring results. The [Stereolib edition](cages/) stays available for comparison.

<a name="motion-and-measurement"></a>

### Motion, measurement and reconstruction · 15 December 2026

These eight studies have versioned links to their articles, source packages, [package checksums](../verification/records/geometry-packages.sha256) and [proof register](../formalizations/). The 91-PDF inventory below retains its original revision.

| Reading guide | Article | Reproduction data |
|---|---|---|
| [012 · Which energy ceilings let a ring turn over?](../families/012/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/energy/README.md) | [universal-energy](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-energy.zip) |
| [013 · How far can every site move from one atom?](../families/013/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/flip/README.md) | [universal-flip](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-flip.zip) |
| [014 · A distant contact can block a reversal](../families/014/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/contacts/README.md) | [universal-contacts](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-contacts.zip) |
| [015 · How many labels must agree at once?](../families/015/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/atlas/README.md) | [universal-atlas](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-atlas.zip) |
| [016 · Three anchors and the distances still missing](../families/016/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/plane/README.md) | [universal-plane](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-plane.zip) |
| [017 · When every neighborhood fits but the ring fails](../families/017/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/path/README.md) | [universal-path](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-path.zip) |
| [018 · What the number of best matches reveals](../families/018/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/gauge/README.md) | [universal-gauge](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-gauge.zip) |
| [019 · A distance forced by three dimensions](../families/019/) | [Study](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/geometry/choice/README.md) | [universal-choice](https://raw.githubusercontent.com/graviterra/stereolib/a03da418a67a4122d98554c581d9f0e74ff4c3f0/docs/research-notes/packages/universal-choice.zip) |

## Constraints and uncertainty

### One exact rational test for strict carrier constraints · 15 December 2026

For bounded integer rows on the unit sphere, replacing all strict tests by one explicit tightening preserves the existence of a solution. The proof covers tangencies and redundant constraints. [Result and scope](closed-search/2026-12-15/) · [Replay](closed-search/2026-12-15/REPLAY.md) · [Download](closed-search/2026-12-15/reproduction.zip) · [Lean theorem](closed-search/2026-12-15/lean/TetraStereo/Combinatorics/LeapClosedResults.lean)

### One rational step preserves all comparison signs · 15 December 2026

After integer scaling, a single explicit tolerance preserves pole and plane-intersection tests throughout a short positive interval. Its geometric premise is [proved in the companion release](closed-search/2026-12-15/). [Result and scope](strict-comparisons/2026-12-15/) · [Replay](strict-comparisons/2026-12-15/REPLAY.md) · [Download](strict-comparisons/2026-12-15/reproduction.zip)

### Small axial uncertainty still permits large minimal obstructions · 15 December 2026

With sufficiently small positive axial tolerance and a fixed carrier threshold, any prescribed number of tests can be individually essential to an infeasible system. The input directions are rational. [Result and scope](small-tolerances/2026-12-15/) · [Replay](small-tolerances/2026-12-15/REPLAY.md) · [Download](small-tolerances/2026-12-15/reproduction.zip)

### When a lost first derivative forces an exact collision · 15 December 2026

For freely varying unit directions observed through affine combinations of projectors, local uniqueness is equivalent to a two-sided distance bound. A missed tangent direction produces distinct configurations with exactly the same report. [Result and scope](projector-collisions/2026-12-15/) · [Replay](projector-collisions/2026-12-15/REPLAY.md) · [Download](projector-collisions/2026-12-15/reproduction.zip)

### A single carrier can be essential at arbitrarily many ring sites · 15 December 2026

For every <i>N</i> ≥ 3 a connected chain of <i>N</i> + 1 rings fails a common orientation test. At each of <i>N</i> rings, deleting one designated carrier comparison restores feasibility with all other tests and coordinates unchanged. [Result and scope](essential-carriers/2026-12-15/) · [Replay](essential-carriers/2026-12-15/REPLAY.md) · [Download](essential-carriers/2026-12-15/reproduction.zip)

### Which uncertainty exponents can measurements produce? · 15 December 2026

For formulas built from sums, minimum, maximum and a common rational scale, one identity characterizes which rates can occur. Linear observations of a compact set realize every passing formula. [Result and scope](uncertainty-exponents/2026-12-15/) · [Replay](uncertainty-exponents/2026-12-15/REPLAY.md) · [Download](uncertainty-exponents/2026-12-15/reproduction.zip)

### Arithmetic from the squared projections of connected triene rings · 15 December 2026

A circuit with <i>n</i> inputs and <i>b</i> products fits on <i>n</i> + 2<i>b</i> rings. A single geometric construction preserves exact solutions, continuous paths and specified recovery exponents. The model varies unit normals on fixed atom positions. [Result and scope](triene-circuits/2026-12-15/) · [Replay](triene-circuits/2026-12-15/REPLAY.md) · [Download](triene-circuits/2026-12-15/reproduction.zip) · [Worked example](https://www.graviterra.org/findings#circuits)

### The same triene circuit works at every formal order · 15 December 2026

Choose the ring layout once. Around its reference field, each input expansion through any finite order lifts uniquely to the geometric equations. Its outputs agree with the arithmetic circuit to that order. [Result and scope](triene-jets/2026-12-15/) · [Replay](triene-jets/2026-12-15/REPLAY.md) · [Download](triene-jets/2026-12-15/reproduction.zip)

### How one exact reading can encode a whole ring chain · 15 December 2026

Choose one squared projection per ring, then add the readings with nonzero rational weights. In this connected chain the sum has degree 4<sup><i>n</i></sup> over the rationals, even though each reading has degree four. The oriented normals together have degree 8<sup><i>n</i></sup>. [Result and scope](radical-chain/2026-12-15/) · [Replay](radical-chain/2026-12-15/REPLAY.md) · [Download](radical-chain/2026-12-15/reproduction.zip)

## Arithmetic

### Arithmetic reconstruction · 15 December 2026

[Family 020](../families/020/) asks how a measurement can isolate a prime when several factors contribute to each reading. The [arithmetic notebook](arithmetic/) contains 293 numbered notes, [an experiment register](arithmetic/notes/evidence.csv) and [replay instructions](arithmetic/notes/REPLAY.md). This collection of written arguments and finite checks has its own index, separate from the 91 Stereolib PDFs.

[Illustrated guide](../ARITHMETIC.pdf) · [Find a note](arithmetic/notes/NOTE_INDEX.md) · [Download the full study](../verification/packages/arithmetic.zip)

## Manuscript editions and evidence

[Original 16-page draft](../manuscript/original/manuscript.pdf) · [Integrated draft](../manuscript/integrated/manuscript.pdf) · [Sources and verification packages](../manuscript/) · [Offline study library](../verification/packages/)

The manuscript snapshots sit outside the original catalogue of 91 standalone PDFs.

## Stereolib library

Start with the [twenty family guides](../CONTENTS.md) for a short argument and its limits. This library preserves all **91 research PDFs** from the [Stereolib snapshot](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/README.md). Some are short examples. Several use the same experiment. Each record links to the original data, a [package checksum](../verification/records/stereolib-packages.sha256) and citation details.

[Overlapping rings](#overlapping-rings-sign-equations-and-lattice-geometry) · [Sign systems](#sign-systems) · [Geometry](#geometry) · [Symmetry](#symmetry) · [Populations](#populations) · [Registration](#registration) · [Isotopes](#isotopes) · [Priority](#priority)

The headings below follow the source package index. Short labels aid browsing. Use the title in the PDF when citing the original work. The edition date here records inclusion in this collection. Each ZIP opens the matching public snapshot. The two isotope-transfer experiments share a paper.

### Overlapping rings, sign equations and lattice geometry

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [When every small set of ring orientations fits](cages/) | [PDF](cages/9419aa0.pdf) | [ring-theorems](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-theorems.zip) |
| [When every ring closes but the molecule cannot](overlap/) | [PDF](overlap/9419aa0.pdf) | [ring-overlap](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-overlap.zip) |
| [One binary decoder, every rank gap](one-decoder/) | [PDF](one-decoder/9419aa0.pdf) | [one-decoder](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/one-decoder.zip) |
| [Missing lattice classes in ring sign systems](seam/) | [PDF](seam/9419aa0.pdf) | [seam](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/seam.zip) |
| [What the observed signs cannot determine](mate/) | [PDF](mate/9419aa0.pdf) | [mate](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/mate.zip) |
| [How many hidden signs does a parity test need?](centers/) | [PDF](centers/9419aa0.pdf) | [centers](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/centers.zip) |
| [When 64 sign words give 92 solutions](triples/) | [PDF](triples/9419aa0.pdf) | [triples](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/triples.zip) |
| [A graph test for minimal sign equations](lengths/) | [PDF](lengths/9419aa0.pdf) | [lengths](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/lengths.zip) |
| [What residues determine about integer points](reslift/) | [PDF](reslift/9419aa0.pdf) | [lengths](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/lengths.zip) |
| [What pairwise measurements can recover](joint/) | [PDF](joint/9419aa0.pdf) | [joint](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/joint.zip) |
| [Beyond three quarters of a binary cube](nonnested/) | [PDF](nonnested/9419aa0.pdf) | [nonnested](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/nonnested.zip) |
| [Ten sites and the ninth dimension](sixth/) | [PDF](sixth/9419aa0.pdf) | [sixth](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/sixth.zip) |
| [Which groups occur in empty simplices?](nine/) | [PDF](nine/9419aa0.pdf) | [nine](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/nine.zip) |
### Sign systems

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [Why six witnesses suffice](rankseven/) | [PDF](rankseven/9419aa0.pdf) | [rankseven](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/rankseven.zip) |
| [When a progression forces a binary counter](monophase/) | [PDF](monophase/9419aa0.pdf) | [monophase](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/monophase.zip) |
| [Why six failures need seven hidden bits](sixcircuit/) | [PDF](sixcircuit/9419aa0.pdf) | [sixcircuit](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/sixcircuit.zip) |
| [When two parity patterns need seven hidden bits](phasecover/) | [PDF](phasecover/9419aa0.pdf) | [phasecover](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/phasecover.zip) |
| [What half the readings determine](halfcover/) | [PDF](halfcover/9419aa0.pdf) | [halfcover](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/halfcover.zip) |
| [When half the readings suffice](tennext/) | [PDF](tennext/9419aa0.pdf) | [tennext](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/tennext.zip) |
| [A relation forced by real sign equations](fibers/) | [PDF](fibers/9419aa0.pdf) | [fibers](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/fibers.zip) |
| [When six solutions suffice](individual/) | [PDF](individual/9419aa0.pdf) | [individual](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/individual.zip) |
| [When every internal sign is free](collapse/) | [PDF](collapse/9419aa0.pdf) | [collapse](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/collapse.zip) |
| [A finite bound for the last internal sign](influence/) | [PDF](influence/9419aa0.pdf) | [influence](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/influence.zip) |
| [Reciprocity in ring signings](singleton/) | [PDF](singleton/9419aa0.pdf) | [reciprocity](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/reciprocity.zip) |
| [Which signs inside a path can matter?](spectrum/) | [PDF](spectrum/9419aa0.pdf) | [path-sign](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/path-sign.zip) |
### Geometry

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [One sign shared by three sites forces odd parity](port/) | [PDF](port/9419aa0.pdf) | [full-sign](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/full-sign.zip) |
| [When every proper piece preserves parity](join/) | [PDF](join/9419aa0.pdf) | [join-parity](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/join-parity.zip) |
| [Two bits across a ring cut](two-bit/) | [PDF](two-bit/9419aa0.pdf) | [mixed-closure](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/mixed-closure.zip) |
| [Which hidden signs must change together?](mixed/) | [PDF](mixed/9419aa0.pdf) | [mixed-closure](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/mixed-closure.zip) |
| [How a six-row failure spreads through a ring](paired/) | [PDF](paired/9419aa0.pdf) | [paired-sextet](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/paired-sextet.zip) |
| [The same ring readings without shared signs](seven/) | [PDF](seven/9419aa0.pdf) | [cut-compression](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/cut-compression.zip) |
| [Seven readings, fourteen signs and six witnesses](columns/) | [PDF](columns/9419aa0.pdf) | [seven-columns](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/seven-columns.zip) |
| [Replacing part of a ring by its exact covers](rigid/) | [PDF](rigid/9419aa0.pdf) | [rigid-signs](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/rigid-signs.zip) |
| [Four reports cancel. One site stands out.](quartets/) | [PDF](quartets/9419aa0.pdf) | [ring-quartets](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-quartets.zip) |
| [The algebra of four-point sums and hidden signs in rings](algebra/) | [PDF](algebra/9419aa0.pdf) | [algebra-rings](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/algebra-rings.zip) |
| [Sharp four-point bounds and the hidden signs of rings](limit/) | [PDF](limit/9419aa0.pdf) | [dillon-limit](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/dillon-limit.zip) |
| [Four-point sums and the uniqueness of ring lifts](unique/) | [PDF](unique/9419aa0.pdf) | [unique-sections](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/unique-sections.zip) |
| [Eight questions for 161 depth assignments](readings/) | [PDF](readings/9419aa0.pdf) | [depth-readings](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/depth-readings.zip) |
| [Parity on the original ring](direct/) | [PDF](direct/9419aa0.pdf) | [direct-sections](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/direct-sections.zip) |
| [Which parity checks survive ring closure?](full/) | [PDF](full/9419aa0.pdf) | [full-shadow](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/full-shadow.zip) |
| [When parity forgets ring closure](entropy/) | [PDF](entropy/9419aa0.pdf) | [direct-entropy](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/direct-entropy.zip) |
| [One flexible choice saves six readings](last/) | [PDF](last/9419aa0.pdf) | [last-reading](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/last-reading.zip) |
| [How complex must the hidden signs be?](walsh/) | [PDF](walsh/9419aa0.pdf) | [two-sign-extension](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/two-sign-extension.zip) |
| [What a second sign can encode](sparse/) | [PDF](sparse/9419aa0.pdf) | [sparse-frontier](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/sparse-frontier.zip) |
| [When eight readings tell us more than 21](window/) | [PDF](window/9419aa0.pdf) | [ring-windows](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-windows.zip) |
| [How many sites does a parity rule need?](span/) | [PDF](span/9419aa0.pdf) | [affine-span](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/affine-span.zip) |
| [Perfect codes on a single ring](flow/) | [PDF](flow/9419aa0.pdf) | [flow-closure](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/flow-closure.zip) |
| [What can one ring closure enforce?](code/) | [PDF](code/9419aa0.pdf) | [contact-code](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/contact-code.zip) |
| [What a distance says about stereochemistry](atom/) | [PDF](atom/9419aa0.pdf) | [atom-distances](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/atom-distances.zip) |
| [When should a measurement change the next question?](adaptive/) | [PDF](adaptive/9419aa0.pdf) | [atom-distances](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/atom-distances.zip) |
| [What can one view of a ring determine?](view/) | [PDF](view/9419aa0.pdf) | [all-views](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/all-views.zip) |
| [Three methylenes and the stereochemistry of a whole ring](mix/) | [PDF](mix/9419aa0.pdf) | [common-parity](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/common-parity.zip) |
| [One drawing, sixty-three E/Z words](lift/) | [PDF](lift/9419aa0.pdf) | [metric-lift](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/metric-lift.zip) |
| [Three notes, four configurations](orient/) | [PDF](orient/9419aa0.pdf) | [oriented-fiber](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/oriented-fiber.zip) |
| [How many ring shapes do 256 configurations need?](flex/) | [PDF](flex/9419aa0.pdf) | [ring-flex](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-flex.zip) |
| [Exact staggering and the two missing configurations](diamond/) | [PDF](diamond/9419aa0.pdf) | [diamond-transport](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/diamond-transport.zip) |
| [When two rings have the same triangles](fiber/) | [PDF](fiber/9419aa0.pdf) | [shape-fiber](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/shape-fiber.zip) |
| [Signed bends and mirror motion](puckering/) | [PDF](puckering/9419aa0.pdf) | [puckering-evidence](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/puckering-evidence.zip) |
| [Shared ring junctions and configuration spaces](shared-junctions/) | [PDF](shared-junctions/9419aa0.pdf) | [shared-junctions](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/shared-junctions.zip) |
### Symmetry

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [Seven sites for a mirror, eight for a pair](intrinsic-signs/) | [PDF](intrinsic-signs/9419aa0.pdf) | [intrinsic-signs](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/intrinsic-signs.zip) |
| [The hardest pair of branched ligands](intrinsic-forks/) | [PDF](intrinsic-forks/9419aa0.pdf) | [intrinsic-signs](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/intrinsic-signs.zip) |
| [Counting exact covers with one atom map](twin-branches/) | [PDF](twin-branches/9419aa0.pdf) | [twin-branches](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/twin-branches.zip) |
| [Which atom maps matter in a population?](finite-actions/) | [PDF](finite-actions/9419aa0.pdf) | [finite-actions](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/finite-actions.zip) |
| [Joint orientation from a marked carbon ring](ternary-rings/) | [PDF](ternary-rings/9419aa0.pdf) | [ternary-rings](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ternary-rings.zip) |
| [Exact cover in a carbon skeleton](composite-rings/) | [PDF](composite-rings/9419aa0.pdf) | [composite-rings](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/composite-rings.zip) |
| [Exact cover when every site can move](moving-sites/) | [PDF](moving-sites/9419aa0.pdf) | [moving-sites](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/moving-sites.zip) |
### Populations

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [How many observations must share one atom map?](dihedral-populations/) | [PDF](dihedral-populations/9419aa0.pdf) | [dihedral-populations](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/dihedral-populations.zip) |
| [Which E/Z assignments can one ring record encode?](tetrahedral-tethers/) | [PDF](tetrahedral-tethers/9419aa0.pdf) | [tetrahedral-tethers](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/tetrahedral-tethers.zip) |
| [Two binary tethers encode triene parity](triene-observation-design/) | [PDF](triene-observation-design/9419aa0.pdf) | [tetrahedral-tethers](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/tetrahedral-tethers.zip) |
| [Measuring distances on the same molecule](stereo-populations/) | [PDF](stereo-populations/9419aa0.pdf) | [stereo-population](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/stereo-population.zip) |
| [What a stereochemical observation preserves](coordination-observation/) | [PDF](coordination-observation/9419aa0.pdf) | [coordination-observations](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/coordination-observations.zip) |
| [Can a chemical record retain a joint E/Z constraint?](common-realization/) | [PDF](common-realization/9419aa0.pdf) | [triene-round-trip](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/triene-round-trip.zip) |
| [Reading alkene stereochemistry from ring closure](projected-alkene/) | [PDF](projected-alkene/9419aa0.pdf) | [projected-alkenes](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/projected-alkenes.zip) |
| [When one record describes every compatible ring](polyene-symmetry-depth/) | [PDF](polyene-symmetry-depth/9419aa0.pdf) | [polyene-symmetry-depth](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/polyene-symmetry-depth.zip) |
### Registration

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [Which features distinguish two cyclic records?](cyclic-registration/) | [PDF](cyclic-registration/9419aa0.pdf) | [ring-registration](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/ring-registration.zip) |
| [How far must a joint reading extend?](registration-distance/) | [PDF](registration-distance/9419aa0.pdf) | [registration-distance](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/registration-distance.zip) |
| [One atom correspondence for coupled stereogenic units](common-frame-transport/) | [PDF](common-frame-transport/9419aa0.pdf) | [common-frame-transport](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/common-frame-transport.zip) |
| [Which branched glycans match their mirror?](glycan-mirror/) | [PDF](glycan-mirror/9419aa0.pdf) | [glycan-mirror](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/glycan-mirror.zip) |
| [Naming cyclic sugars from their graphs](cyclic-glucan-names/) | [PDF](cyclic-glucan-names/9419aa0.pdf) | [cyclic-glucan-names](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/cyclic-glucan-names.zip) |
### Isotopes

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [How many isotope patterns make a cubane model chiral?](cubane-isotope-chirality/) | [PDF](cubane-isotope-chirality/9419aa0.pdf) | [cubane-chirality](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/cubane-chirality.zip) |
| [A cycle in isotope priority](isotope-priority/) | [PDF](isotope-priority/9419aa0.pdf) | [isotope-priority-cycle](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/isotope-priority-cycle.zip) |
| [Ligand priority in labelled carbon cages](isotope-cage/) | [PDF](isotope-cage/9419aa0.pdf) | [isotope-cages](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/isotope-cages.zip) |
| [One isotope reverses a pentaprismane descriptor](prism-mass/) | [PDF](prism-mass/9419aa0.pdf) | [prism-masses](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/prism-masses.zip) |
| [Carbon and hydrogen labels together](joint-isotope/) | [PDF](joint-isotope/9419aa0.pdf) | [joint-isotopes](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/joint-isotopes.zip) |
| [When isotope transfer reverses a descriptor](late-isotope/) | [PDF](late-isotope/9419aa0.pdf) | [late-isotope-transfer](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/late-isotope-transfer.zip) · [endocyclic-rule4a](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/endocyclic-rule4a.zip) |
### Priority

| Reading guide | PDF | Reproduction data |
|---|---|---|
| [Fresh comparisons at both alkene ends](first-return-correction/) | [PDF](first-return-correction/9419aa0.pdf) | [fresh-alkene-correction](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/fresh-alkene-correction.zip) |
| [When equivalent sites receive different letters](alkene-orbit/) | [PDF](alkene-orbit/9419aa0.pdf) | [alkene-orbit](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/alkene-orbit.zip) |
| [When symmetry rules out a reported E/Z assignment](programmable-ring-priorities/) | [PDF](programmable-ring-priorities/9419aa0.pdf) | [programmed-ring-returns](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/programmed-ring-returns.zip) |
| [How auxiliary order changes a ring alkene descriptor](unmarked-fork/) | [PDF](unmarked-fork/9419aa0.pdf) | [unmarked-rule4a](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/unmarked-rule4a.zip) |
| [Two ordinary chiral units against one](three-child-rule4a/) | [PDF](three-child-rule4a/9419aa0.pdf) | [three-child-rule4a](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/three-child-rule4a.zip) |
| [Identical child labels, opposite assignments](tied-child-rule4a/) | [PDF](tied-child-rule4a/9419aa0.pdf) | [tied-child-rule4a](https://raw.githubusercontent.com/graviterra/stereolib/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/packages/tied-child-rule4a.zip) |
