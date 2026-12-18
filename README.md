# Graviterra Mathematics

**How much can you learn about a whole structure from a few measurements?** A question about the shapes of molecular rings led to 20 studies spanning geometry, music, lattice points and prime numbers.

[**Cite this work**](CITATION.md) · [Original writing and figures · CC BY 4.0](LICENSE) · [Software · Apache 2.0](formalizations/lean/LICENSE) · [Scope and exceptions](CITATION.md#licenses-by-material)

[**Results by subject**](#theorems-and-proofs-by-subject) · [**Lean proofs by name**](formalizations/THEOREMS.md) · [All 20 guides](CONTENTS.md) · [Papers and data](preprints/) · [Reproduce a result](verification/)

## Permutation cycles and ground-state symmetry at a return in total spin

Two eight-site rings have the same sequence of ground spins. Only one returns with opposite reflection parity. The difference is decided while a triplet lies below both singlets. Weighted counts of permutation cycles recover the symmetry of the full ground space.

[**Paper · 16 pages**](preprints/spin-return/2026-12-18/manuscript.pdf) · [Explore the rings](https://www.graviterra.org/spin-return) · [Proof guide](preprints/spin-return/2026-12-18/docs/papers/spin-symmetry-return/README.md) · [Spin precedents](preprints/spin-return/2026-12-18/docs/papers/spin-symmetry-return/loop-precedent.md) · [Mathematical precedents](preprints/spin-return/2026-12-18/docs/papers/spin-symmetry-return/math-precedent.md) · [Reproduction ZIP](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/spin-return/2026-12-18/reproduction.zip)

## When the singlet returns in a six-spin magnet

A singlet gives way to a triplet and then a different singlet. We find the exact exchange window for this return, count five independent ground states at its peak and locate a later change that leaves the spin unchanged.

[**Paper · 15 pages**](preprints/v6-reentry/2026-12-18/manuscript.pdf) · [Explore the diagram](https://www.graviterra.org/v6-reentry) · [Proof guide](https://github.com/graviterra/stereolib/blob/main/docs/research-notes/v6-reentry.md) · [Reentry precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/reentry-precedent.md) · [Five-state precedents](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/multiplicity-precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-reentry/2026-12-18/reproduction.zip)

## One Pauli pattern reveals what two axes hide

On 50 sites, **128 mutually orthogonal states** can agree on every X/Z experiment. For any finite honeycomb graph with a perfect matching, one fixed X/Y/Z pattern determines every density in the span of the matching singlets. Explore the three solid patches and see how the odds of guessing a hidden sign change with the number of copies.

[**Expanded paper · 83 pages**](preprints/clar-readout/2026-12-18/manuscript.pdf) · [Experiment](https://www.graviterra.org/clar-number) · [Results and proof scope](preprints/clar-readout/2026-12-18/) · [Prior art](preprints/clar-readout/2026-12-18/novelty-audit.md) · [Download ZIP](preprints/clar-readout/2026-12-18/reproduction.zip)

## Four loops and the energy variance of a six-spin singlet

Four different rings describe one singlet. When the twelve exchange strengths vary, **the energy variance equals the squared distance to the nearest choice that keeps this state an eigenstate**. The four alternating sums around the rings give both quantities directly.

[**Paper · 13 pages**](preprints/v6-variance/2026-12-17/manuscript.pdf) · [Interactive experiment](https://www.graviterra.org/v6-variance) · [Proof guide](preprints/v6-variance/2026-12-17/verification.md) · [Historical precedent](preprints/v6-variance/2026-12-17/precedent.md) · [Reproduction package](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-variance/2026-12-17/reproduction.zip)

## How many states can give exactly the same spin readings?

On one 50-site graph, **128 mutually orthogonal states** can give identical joint probabilities for every independent choice of X or Z at each site. That is the exact maximum. Require one common axis and even three bond drawings can hide a continuous circle of states. The 28-site example has a two-axis maximum of **16**.

[**Paper · 17 pages**](preprints/clar-readout/2026-12-17/manuscript.pdf) · [Results and proof scope](preprints/clar-readout/2026-12-17/) · [Lean theorem](preprints/clar-readout/2026-12-17/lean/TetraStereo/Combinatorics/UniversalMolClarLaw.lean) · [Download ZIP](preprints/clar-readout/2026-12-17/reproduction.zip)

## What can two readings tell us about a third?

Read two independent bits and their parity. Two systems of nested subspaces can agree at the median and give identical Gaussian laws for every pair at every threshold. Keep the top quarter of each reading and the three-way spreads differ by **45/1024**. Both systems preserve exact independence from an outside bit, even after matrix operations.

**All seven readings of three bits fit one rational limit.** For each nonempty subset of the three coins, record whether the number of heads is odd. Two ways of reaching the seventh reading give different integer vectors. The difference is even, which lets the construction make every corresponding threshold cut agree. The [written proof](preprints/gaussian-flags/seven-closure/SEVEN.md) gives nested Gaussian covariance and exact independence on separate linear blocks. Lean checks the seventh threshold identity, joint Gaussian ranks and the exact matrix product rule on the same family of rational subspaces. For any pair of model flags, [one midpoint](preprints/gaussian-flags/seven-closure/MIDPOINT.md) satisfies the distance inequality against every test filtration in the distinguished lattice. Lean proves uniqueness at every cutoff and identifies twice this midpoint with the sum recovered from the cuts. The [finite obstruction](preprints/gaussian-flags/nested-geometry/LAYER.md) still applies to finite rational systems under its hypotheses.

**Can averaging erase a covariance error?** Each block can fail on a different comparison. Yet for independent weighted products of signed rational blocks with fair scores of −1 and +1 and total variance one, at least one of six comparisons has mean squared error **at least 1/60**. [The proof](preprints/gaussian-flags/transport-gap/) gives a positive bound for every fixed limit on the number of real score levels per block. General finite rational approximation remains open. [Lean theorem](preprints/gaussian-flags/transport-gap/lean/TetraStereo/Combinatorics/FlagCost.lean#L2457) · [Kernel replay](preprints/gaussian-flags/transport-gap/fresh-replay.log)

**How many tests establish independence?** In dimension $n$, one suitable chain of at most $n$ nonzero subspaces and compatible projections control rational matrix tests of every size. The [four-dimensional example](preprints/gaussian-flags/rational-approximation/) passes every sum and intersection test. A single matrix relation detects the dependence. [Lean criterion](preprints/gaussian-flags/rational-approximation/lean/TetraStereo/Combinatorics/RationalSplit.lean#L1066) · [Limits on rational approximation](preprints/gaussian-flags/rational-approximation/LIMITS.md)

[**How the seven readings fit**](preprints/gaussian-flags/seven-closure/) · [Final Lean theorem](preprints/gaussian-flags/seven-closure/lean/TetraStereo/Combinatorics/SevenDistance.lean#L928) · [Proof map](preprints/gaussian-flags/seven-closure/FORMAL.md) · [Reproduction package](preprints/gaussian-flags/seven-closure/reproduction.zip)

[**See how the two systems differ**](preprints/gaussian-flags/) · [Proof](preprints/gaussian-flags/absolute-independence/HISTORY.md) · [What covariance adds](preprints/gaussian-flags/absolute-independence/REDUCTION.md) · [Verification](verification/records/gaussian-flags.sha256)

## What is real about resonance?

Two lists of spin pairings on benzene give the same state, amplitude for amplitude. The six pairings have exactly one independent relation. Restrict the pairs to ring edges and the ambiguity disappears. A separate proof shows why even the pattern of zero amplitudes identifies the active ring-edge pairings of benzo[a]coronene in this model.

[**Illustrated note**](preprints/resonance/2026-12-17/resonance.pdf) · [Mathematics and sources](preprints/resonance/2026-12-17/) · [Lean proofs](preprints/resonance/2026-12-17/lean/TetraStereo/Combinatorics/) · [Download ZIP](preprints/resonance/2026-12-17/reproduction.zip)

## Can one number identify a ring?

Take four unit rods joined in a loop. Two readings at +1 and −1 recover its shape up to proper motion and the eight ring symmetries. Each reading alone loses information. With one continuous invariant reading, a gain limit of one and error of ±1.5, every optimum must ignore the shorter diagonal. The loss measures ambiguity in sorted squared diagonals.

[**One base for every ring**](preprints/ring-readings/2026-12-16/one-base-for-every-ring.pdf) · [**What an optimal reading must forget**](preprints/ring-readings/2026-12-16/what-an-optimal-reading-must-forget.pdf) · [Lean proofs and sources](preprints/ring-readings/2026-12-16/)

## How much depth can a drawing hide?

**[One direction and four marks determine a spatial ring](preprints/four-marks/2026-12-16/four-marks.pdf)** · 16 December 2026

A drawing and 22 edge lengths admit **705,432** closed lifts. Only **2,730** avoid all unintended intersections. Each surviving lift is determined by one direction and four marked positions. Change one vertex at a time and the marks slide along a path. The two components each contain **1,365** lifts, with a maximum shortest distance of **44** flips.

[![A projected ring with five edges through one point, and the depths of a simple lift.](preprints/four-marks/2026-12-16/ring.svg)](https://www.graviterra.org/discoveries#four-marks)

[**Move the four marks**](https://www.graviterra.org/discoveries#four-marks) · [Read the proof](preprints/four-marks/2026-12-16/manuscript.md) · [Reproduce the result](preprints/four-marks/2026-12-16/reproduction.zip) · [Check the Lean sources](preprints/four-marks/2026-12-16/BUILDING.md)

## Can return counts reveal an entire system?

**[Universal reconstruction of finite systems of reversible moves](preprints/reversible-reconstruction/2026-12-16/universal-reconstruction.pdf)** · Research manuscript, 16 December 2026

On seven states, two systems can give identical return counts for every individual walk. Ask how many starting states work for two particular walks together and the answers are **one and zero**. For systems of up to **8,597 states**, all tests using at most five walks from the same start determine every named reversible move up to a single relabeling, even when moves can be blocked.

[![One block of a labelled ring. The upper path encodes a walk and the orange paths each retrace the first move.](preprints/reversible-reconstruction/2026-12-16/block.svg)](preprints/reversible-reconstruction/2026-12-16/#91-reconstruction-using-rings-of-degree-at-most-three)

[**Read the 15-page PDF**](preprints/reversible-reconstruction/2026-12-16/universal-reconstruction.pdf) · [Mathematical proof](preprints/reversible-reconstruction/2026-12-16/#53-a-group-constraint-beyond-the-polynomial-optimum) · [Ring closure and chemical scope](preprints/reversible-reconstruction/2026-12-16/#9-application-to-finite-ring-constraints) · [Lean theorem](preprints/reversible-reconstruction/2026-12-16/lean/TetraStereo/Combinatorics/UniversalMolPortDoubling.lean#L21) · [Download the sources](preprints/reversible-reconstruction/2026-12-16/reproduction.zip)

## How many sites determine a ring?

**Three prime lengths give three different answers.** A binary ring of length 3 needs order 2, length 7 needs order 4, and length 11 needs order 6. For any pair of rings, count matching sites under each allowed alignment. Lean proves that the multiplicity of a single polynomial root gives the first order at which the two arrangements can be told apart.

[![Two eleven-site rings agree at order four, then give counts of 52 and 68 at order six.](preprints/ring-order/2026-12-16/eleven.svg)](preprints/ring-order/2026-12-16/four-site-recovery/ELEVEN.md)

[**Read the paper**](preprints/ring-order/2026-12-16/ring-order-law.pdf) · [Explore the three studies](preprints/ring-order/2026-12-16/) · [Check the exact law in Lean](preprints/ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawPolynomial.lean#L69) · [Download the proof package](preprints/ring-order/2026-12-16/reproduction.zip)

**[When decay turns into growth on prime rings](preprints/ring-order/2026-12-16/direction/)** Six-site readings identify the ring whenever more than a quarter of the nonzero changes of step preserve its pattern around one center. In the [29-site example](preprints/ring-order/2026-12-16/direction/TURN.md), the test falls at the first step, begins rising at the second and exceeds its starting value at the third. [Lean results](preprints/ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawXResults.lean) · [490-module archive](preprints/ring-order/2026-12-16/direction/reproduction.zip)

**[When does a six-site test recover a binary ring?](preprints/ring-order/2026-12-16/return/)** A 29-site ring gives a useful warning. The first step of a reconstruction test loses ground, yet a later step guarantees recovery. Lean proves that once this test rises, every subsequent step rises. The [decoder](preprints/ring-order/2026-12-16/decoder/) uses only the parity table. Whether it succeeds at every prime length remains open. [471-module archive](preprints/ring-order/2026-12-16/return/reproduction.zip) · [Exact examples](preprints/ring-order/2026-12-16/return/EXAMPLES.md)

**[Six sites suffice at every safe prime](preprints/ring-order/2026-12-16/selector/)**. For a prime p with (p − 1)/2 also prime, the full table of six-offset readings identifies every binary ring under the allowed symmetries. Eleven shows six is sharp across this family. For p ≥ 7, exactly **6p + 2** labeled words fail to isolate opposite directions by pair correlations. Each has a [centered fourfold symmetry](preprints/ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawQDilation.lean#L51) that lets the proof recover it anyway. [Exact count](preprints/ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawQCensus.lean#L27) · [392-module archive](preprints/ring-order/2026-12-16/selector/reproduction.zip)

At length 31, [twelve sites suffice for every word and six for the certified example](preprints/ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawQResults.lean#L16). The [earlier proof](preprints/ring-order/2026-12-16/prime/) gives an upper bound of 18 for every prime. The optimal constant over all prime lengths remains between six and eighteen.

The measurements pool starts and steps and allow a global color exchange. **Which families of rings admit a fixed bound on the number of sites per reading?** Exactly those with a bounded number of distinct prime divisors. The [Fourier supplement](preprints/ring-order/2026-12-16/fourier/) proves the unrestricted upper bound for every positive length. [Family theorem](preprints/ring-order/2026-12-16/lean/TetraStereo/Combinatorics/FourLawFUpper.lean#L25) · [Download the full proof](preprints/ring-order/2026-12-16/fourier/reproduction.zip)

## When every tick tells the same story · 16 December 2026

**[Two different prime periods can produce identical counts forever.](preprints/ring-observations/2026-12-16/four-counts/)** On a ring of 1,470 sites, change 204 signs in each of two patterns. One originally repeated every five sites, the other every seven. Every pooled count agrees. One four-site measurement separates the pair, giving **4,518 and 4,590**. [Lean statement](preprints/ring-observations/2026-12-16/lean/TetraStereo/Combinatorics/UniversalRecoverFourSites.lean#L29) · [Paper](preprints/ring-observations/2026-12-16/four-counts/four-counts.pdf)

[Explore all 15 studies](preprints/ring-observations/2026-12-16/), including [a single chain that realizes joint motion rates](preprints/ring-observations/2026-12-16/moving-rates/) and [eight rings that hide a large error](preprints/ring-observations/2026-12-16/fiber-connected/).

## What survives 29 flips? · 16 December 2026

**[Three counts recover the prime period of a damaged ring.](preprints/ring-witnesses/2026-12-16/)** A pattern repeats every 2, 3, 5 or 7 sites. Even after 29 of 210 signs change, the exact totals at steps **1, 5 and 119** identify the original period. Lean proves that these three readings suffice. A separate finite certificate rules out all 22,155 fixed pairs of ticks. At 30 flips even the complete ring can be ambiguous.

[Read the argument](preprints/ring-witnesses/2026-12-16/PROOF.md) · [Lean proof](preprints/ring-witnesses/2026-12-16/lean/TetraStereo/Combinatorics/LeapTrioResults.lean#L44) · [Two-count witnesses](preprints/ring-witnesses/2026-12-16/pairs/) · [Related ring theorems](preprints/ring-witnesses/2026-12-16/RESULTS.md) · [Reproduction package](preprints/ring-witnesses/2026-12-16/reproduction.zip)

## An explicit cutoff for Zakharov’s conjecture in dimension five

**[For every prime *p* > T(106), the finite-field maximum equals the hollow-polytope maximum.](preprints/zakharov/threshold-2026-12-16/)** Lean verifies both inequalities with a cutoff specified by a recurrence. No unknown coordinates or exceptional primes enter that bound. The [formal bounds are 42 ≤ *L*(5) ≤ 123 and *L*(4) ≤ 33](preprints/zakharov/endpoint-2026-12-16/). Both exact maxima remain open. For dimension four, [Peng and Wu’s separate preprint](https://doi.org/10.5281/zenodo.25066650) reports the stronger bound of 32.

**Why can’t 124 vertices fit?** The geometry forces at least eleven supporting equations. If five are independent, [a quadratic test](preprints/zakharov/endpoint-2026-12-16/lean/TetraStereo/Combinatorics/SilentResult.lean#L15) separates a point from at most four vertices that would have to reproduce its readings. Otherwise at least 122 vertices must fit into [at most 121 places](preprints/zakharov/endpoint-2026-12-16/lean/TetraStereo/Combinatorics/LowBudget.lean#L77) once we count which coordinate parities are available.

[Read the two cases](preprints/zakharov/endpoint-2026-12-16/) · [Lean statement](preprints/zakharov/endpoint-2026-12-16/lean/TetraStereo/Combinatorics/EndpointResult.lean#L37) · [Verify the bounds](preprints/zakharov/endpoint-2026-12-16/REPLAY.md)

**[Why 45 points become 42](preprints/zakharov/cap-2026-12-16/)**. Five coordinates with values −1, 0 and 1 give 243 possible sites. Forbid triples whose centroid is integral and 45 sites can coexist. Also require the empty-simplex subset test and the exact maximum falls to **42**. The eight winning layouts give **six affine types**. A count of repeated displacements distinguishes them. [None accepts a 43rd point anywhere in rational five-space](preprints/zakharov/cap-2026-12-16/EXTENSIONS.md). This computer-assisted classification leaves the unrestricted value of L(5) open.

[See all eight layouts](preprints/zakharov/cap-2026-12-16/layouts.txt) · [Check the six types in Python](preprints/zakharov/cap-2026-12-16/distinctions.py) · [Reproduction package](preprints/zakharov/cap-2026-12-16/reproduction.zip)

**[Can 121 vertices fit?](preprints/zakharov/reflections-2026-12-16/reflections/)** When you reduce five integer coordinates modulo three, only 243 positions remain. A nonvertex lattice point belonging to just one maximal marked face rules out a reflected copy of the positions occupied outside that face. [Lean verifies the count](preprints/zakharov/reflections-2026-12-16/lean/TetraStereo/Combinatorics/TernaryJoint.lean#L50) for any finite collection of such points on the same face, even when their reflected copies overlap.

The written argument finds a specific requirement for 121 vertices. Two maximal marked faces would have to share at least four nonvertex lattice points that lie on no other such face and span at least a plane. The proof also excludes [one tetrahedral arrangement](preprints/zakharov/reflections-2026-12-16/reflections/TETRA.md). The proposed upper bounds of [121 in dimension five](preprints/zakharov/reflections-2026-12-16/proof/BOUND121.md) and [31 in dimension four](preprints/zakharov/reflections-2026-12-16/frontier/THIRTYONE.md) still require geometric arguments outside Lean. [Research guide](preprints/zakharov/reflections-2026-12-16/) · [Verification](preprints/zakharov/reflections-2026-12-16/REPLAY.md) · [Reproduction package](preprints/zakharov/reflections-2026-12-16/reproduction.zip)

[**What does a repeated residue tell us?**](preprints/zakharov/endpoint-2026-12-16/congruences/) Under two bounds on lattice points, a pair of same-parity vertices must share at least three maximal supports if each repeats somewhere modulo three. A six-vertex simplex attains three. The assumptions remain to be justified at 123 vertices.

The cutoff proof allows the points to move. A test that succeeds separately on each list of labels can be replaced by one that works globally, under [precise conditions on the field and coordinates](preprints/zakharov/threshold-2026-12-16/#why-local-information-suffices).

[Proof guide](preprints/zakharov/threshold-2026-12-16/PROOF.md) · [Lean theorem](preprints/zakharov/threshold-2026-12-16/lean/TetraStereo/Combinatorics/ShortExactResult.lean#L103) · [Kernel replay](preprints/zakharov/threshold-2026-12-16/REPLAY.md) · [Reproduction package](preprints/zakharov/threshold-2026-12-16/reproduction.zip)

## New proofs · 15 December 2026

**[When does a single rational step decide feasibility?](preprints/closed-search/2026-12-15/)** For bounded integer rows on the unit sphere, replacing all strict tests by one explicit tightening preserves the existence of a solution. The proof covers tangencies and redundant constraints. [Lean proof](preprints/closed-search/2026-12-15/lean/TetraStereo/Combinatorics/LeapClosedResults.lean)

**[How can two rings encode a product?](preprints/triene-circuits/2026-12-15/)** A triene ring can represent a number and its square. Taking the difference of two squares lets a chain represent a rational arithmetic circuit with one ring per input and two per multiplication. [The same layout works at every formal order](preprints/triene-jets/2026-12-15/) around its reference field. The model fixes the atom positions and imposes equations on the readings. [Worked example](https://www.graviterra.org/findings#circuits)

**[How many labels must a zero-sum test inspect?](preprints/hollow-selection/2026-12-15/)** For an odd prime *p*, every group of at most *p* − 1 labels can pass and all global selections still fail, even at any prescribed prime-power counting precision. Testing unions of up to *p* labels guarantees that every choice works.

**[How much can one exact sum carry?](preprints/radical-chain/2026-12-15/)** Choose one squared projection per ring and add them with nonzero rational weights. For the fixed-seed chain each reading has degree four. The sum generates the entire field of readings, of degree 4<sup><i>n</i></sup>. The oriented normals together have degree 8<sup><i>n</i></sup>.

### What measurements can miss

- [An invisible tilt forces exact collisions](preprints/projector-collisions/2026-12-15/) for affine reports on independent unit projectors. Extra equations can remove these ambiguities.
- [Which recovery exponents can occur?](preprints/uncertainty-exponents/2026-12-15/) One identity characterizes the realizable formulas built from addition, minimum, maximum and division by a common positive integer.
- [One essential carrier at each of arbitrarily many rings](preprints/essential-carriers/2026-12-15/) gives a connected rational pose with distinct sites and no crossings of nonincident bonds.
- [Small axial uncertainty](preprints/small-tolerances/2026-12-15/) still allows arbitrarily large minimal families of rational probes.
- [One rational step preserves all comparison signs](preprints/strict-comparisons/2026-12-15/) in a specified interval. The [geometric proof](preprints/closed-search/2026-12-15/) now shows that this preserves feasibility.

Each of these nine packages includes a proof guide, the Lean sources, a separate kernel replay log and a reproduction archive. Across the nine, **86 new modules** contain **294 explicit kernel-authority checks**. These counts exclude reused dependencies. Independent expert review and assessment of historical novelty remain open.

## Finite geometry

**[Zakharov’s Conjecture 1.6 in dimension five](preprints/zakharov/2026-12-15/)**

Pick *p* vectors from a set of five-coordinate vectors modulo a prime *p*, allowing repetitions. How large can the set be if the only way to sum to zero is to pick the same vector every time?

For every prime *p* above [the explicit cutoff T(106)](preprints/zakharov/threshold-2026-12-16/#how-large-is-the-bound), [Lean proves the equality](preprints/zakharov/threshold-2026-12-16/lean/TetraStereo/Combinatorics/ShortExactResult.lean#L111)

> <i>w</i>(𝔽<sub><i>p</i></sub><sup>5</sup>) = <i>L</i>(5)

The left side is the largest possible set size. The right side is the largest vertex count of a hollow rational polytope in dimension at most five. Edel’s construction achieves 42. The [Lean upper bound of 123](preprints/zakharov/endpoint-2026-12-16/lean/TetraStereo/Combinatorics/EndpointResult.lean#L37) improves the earlier [bound of 124](preprints/zakharov/two-2026-12-16/lean/TetraStereo/Combinatorics/TwoBound.lean#L73) from the approach of [Wu and Peng, §4](https://doi.org/10.5281/zenodo.25068162). Whether 43 vertices fit remains open.

[Proof guide](preprints/zakharov/2026-12-15/zakharov/) · [Eight named results](formalizations/THEOREMS.md#zakharovs-conjecture-in-dimension-five) · [Verification](preprints/zakharov/2026-12-15/REPLAY.md) · [Cite the proof](CITATION.md#zakharovs-stabilization-conjecture-in-dimension-five)

**[When can local readings be made global?](preprints/zakharov/descent-2026-12-15/)** Lean proves a direct construction that keeps four independent prime-valued readings fixed. With three fixed readings, failure forces four groups of labels whose directions have a cross-ratio outside the prime field. The [proof guide](preprints/zakharov/descent-2026-12-15/PROOF.md) explains why three directions always align and what a fourth can change.

**[Two zero-sum tests in one finite field](preprints/zakharov/transport-2026-12-15/)**. For each list of *p* labels containing at least two different labels, choose an affine function with nonzero sum on the list. Require prime-field values only at the listed points, and the maximum is *L*(5). Require prime-field values at every point, and the maximum is *w*(*p*, 5). [Lean proves both statements](preprints/zakharov/transport-2026-12-15/lean/TetraStereo/Combinatorics/ShortTransportResult.lean#L35) in one specified finite extension for every prime above an explicit bound.

The [same work](preprints/zakharov/transport-2026-12-15/#what-is-now-numerical) also gives a single finite test for *L*(5) = 42. The test has yet to be evaluated. [A 42-point example](preprints/zakharov/transport-2026-12-15/GEOMETRY.md) escapes every rational affine embedding into a ternary cube.

**[One set of integer points works for many moduli](preprints/zakharov/moduli-2026-12-15/)**. In dimension five, one lattice maximizer works at every modulus whose prime factors are sufficiently large. The same points work for prime powers and products of different primes. A [six-point example](preprints/zakharov/moduli-2026-12-15/#six-points-that-pass-at-71-and-fail-at-every-larger-length) passes at 71 and fails at every larger length.

**[Twelve lines rule out a six-point gap](preprints/zakharov/kernel-2026-12-15/)**. For every prime above 2<sup>1,048,576</sup>, the finite-field and lattice maxima in dimension five differ by at most **five**. A configuration large enough to give a gap of six would force both maxima to be at least 48, contradicting the required smaller value of 42. [Lean theorem](formalizations/THEOREMS.md#the-five-point-bound)

For moduli whose prime factors all exceed the displayed cutoff, any two weak maxima in dimension five differ by at most five. [The comparison table](preprints/zakharov/moduli-2026-12-15/#where-two-answers-can-still-differ) leaves at most five sizes once *L*(4) is known. Across all cases those sizes lie [between 43 and 53](preprints/zakharov/axes-2026-12-15/). [Geometry of the 48 labels](preprints/zakharov/rigidity-2026-12-15/)

**[Can complex coordinates settle the 43-point question?](preprints/zakharov/ideal-tests-2026-12-15/)** A complex solution to any one of the systems would guarantee a rational configuration of the same size, possibly through a different system. Lean also proves that *L*(5) = 42 exactly when one specified integer is nonzero. Its value remains unknown. [The 215-coordinate tests](preprints/zakharov/bounded-tests-2026-12-15/) · [When a prime changes the answer](preprints/zakharov/ideal-tests-2026-12-15/#a-formula-for-a-sufficient-threshold)

**[Which distances meet at the same atom?](formalizations/twelve-cell/coordinates.md)** · Six counts leave four pairs of ring patterns tied. One bit from a proximity graph separates them all. [Lean proves](formalizations/twelve-cell/coordinates.md#proof-register) that the 216 points may arrive in any order, with errors up to 0.000100 Å per coordinate in the twelve-cell model.

**[A first measurement saves one position on a ring](formalizations/twelve-cell/)** · One fixed pattern needs five positions. Let the count of opposite-cell disagreements choose the pattern and four suffice. The [18 named results](formalizations/twelve-cell/#proof-register) cover all 4,096 binary inputs in the twelve-cell model.

**[Six results at the interface of chemistry and mathematics](FINDINGS.md)** · Why a partial molecular record can lose information in conversion, how to choose a decisive distance, and when five sites can settle a handedness check. Each example pairs its mathematical assumptions with the consequence for a chemist.

**[Eight further studies in ring geometry](preprints/geometry/2026-12-15/)** · Two rings share every triangle, yet only one is chiral. In an eight-site cube, a strict angle condition excludes one irrational bond length. When two measurements can vary, the first exact decimal hits in [two specified windows](preprints/geometry/2026-12-15/#guard) require **340 and 1,494 places**. [Browse the 223 Lean entry checks](preprints/geometry/2026-12-15/ASSERTIONS.md).

## Research highlights

### One count determines an infinite sequence

Take a 14-dimensional simplex, the higher-dimensional analogue of a triangle. Enlarge it by factors of 1, 2, 3 and so on, counting points with integer coordinates at each step. [Two examples](preprints/empty-simplices/2026-12-15/data/coordinates.json) agree through the first five steps. At the sixth, one contains **38,778** points and the other **38,781**.

That difference of three determines which of [two possible sequences](preprints/empty-simplices/2026-12-15/) follows. The [classification](preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean#L41) assumes the edge quotient is (ℤ/5ℤ)² and every integer point at step *j* is a sum of *j* vertices for *j* from 1 to 5, allowing repetitions. Lean proves [`EmptySimplexFive.sixth_test`](preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexClassification.lean#L56) in homogeneous coordinates.

[Read the 16-page draft](preprints/empty-simplices/2026-12-15/manuscript.pdf) · [See the answer to Abend and Schymura’s growth question](families/001/) · [Replay the proof](preprints/empty-simplices/2026-12-15/REPLAY.md)

### Three bridges agree in pairs

Three bridges join the same two benzene rings in a fixed projection. Each of eight double bonds has two possible settings, E and Z. Set all eight to E. Each pair of bridges agrees on how far apart the rings must sit in depth. **Each pair gives a different answer.**

[![Bridges A and B agree at 0, A and C at 5.12, and B and C at 5.20 angstroms. No column contains three dots.](assets/bridges.svg)](families/002/)

What if we change some of the eight settings? Starting from [the prescribed steps](families/002/#a-projection-with-a-forced-letter), the Lean proof of [`word_law`](formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L64) checks all 256 choices. Sixteen fit together. In every one, [the eighth site must be Z](formalizations/lean/TetraStereo/Combinatorics/UniversalWordLaw.lean#L70).

### Two chords reveal a difference that every three-note test misses

[Listen to the two chords](experiments/). Each contains every interval from one to six semitones exactly once. Now use their shapes as stencils on a 24-step octave. Two patterns in the recording agree on all 253 three-note counts. Slide the second stencil around the clock in both directions. It fits **once** in one pattern and **twice** in the other.

[See the finite census and musical sources](families/008/) · [Try the four-carbon version after rounding](families/008/#does-the-difference-survive-rounding)

### Seven mixed readings isolate a prime

Each of [seven supplied readings](families/020/) combines three prime factors of 1,611,580,399. Multiply the integer by the readings whose tests have an even number of ones, then divide by the other four readings. Six primes cancel, leaving **83,521 = 17⁴**. The [general identity](preprints/arithmetic/notes/196-interval-masses.md) explains when several primes stay tied. Obtaining enough information efficiently from an arbitrary integer remains open.

[Work through the illustration](ARITHMETIC.pdf) · [See the 39 Lean results](formalizations/arithmetic/) · [Read 23 findings](preprints/arithmetic/notes/DISCOVERIES.md) · [Browse 293 notes](preprints/arithmetic/notes/NOTE_INDEX.md) · [Check the arithmetic](verification/#check-the-arithmetic-in-family-020)

### What must come from the same prime?

Eleven exact measurements on pairs of coordinates recover all **31 directional products** in a three-coordinate experiment over the five-element field. The key is to keep track of which conditions hold for the same prime. Among 3,003 possible sets of ten such tests, none separates every label. Of 1,365 sets of eleven, twelve succeed.

[See the sharp count and proof](families/011/ARITHMETIC.md) · [Inspect the Lean separation theorem](formalizations/THEOREMS.md#family-011) · [Replay the 14 tables](verification/#check-the-arithmetic-in-family-020)

## Theorems and proofs by subject

[Arithmetic](#arithmetic-and-lattices) · [Ring geometry](#ring-geometry-and-shared-constraints) · [Motion](#motion-and-configuration-spaces) · [Measurement](#measurement-and-reconstruction)

Each result links to a guide with examples and assumptions. The [Lean index](formalizations/THEOREMS.md) includes the nine new packages, the Zakharov results and the original 146 selected declarations across 18 families. The [proof register](formalizations/) records their scope and source versions. A finite calculation covers the cases tested.

### Arithmetic and lattices

**[001 · Logarithmic cyclicity deficit](families/001/)**<br>
For empty lattice simplices in dimension *d*, the gap between *d* and the largest cyclicity rank grows logarithmically. The ratio to log(*d* + 1) has a positive limit with an [exact formula](preprints/empty-simplices/2026-12-15/#what-is-the-leading-constant). Its numerical value remains open.<br>
Lean [`logarithmic`](preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexOrdinary.lean#L100) and [`leading`](preprints/empty-simplices/2026-12-15/lean/TetraStereo/Combinatorics/EmptySimplexLimit.lean#L55) · [Proof scope](preprints/empty-simplices/2026-12-15/AUDIT.md)

**[004 · Sharp rank gap](families/004/)**<br>
In these bipartite systems, the number *h* of sites per side is a power of two at least four. The largest gap between the real rank of the sign rows and the binary rank of their half-differences is ⌊(2*h* − 3)/5⌋.<br>
[Written proof](preprints/seam/) · [Supporting Lean lemmas](formalizations/THEOREMS.md#family-004)

**[005 · Distinguished parity obstruction](families/005/)**<br>
For locally valid sign tables in this model, joining along a tree preserves parity exactly when the class θ vanishes. With hidden signs, every proper connected subtree can pass while the tree fails.<br>
[Written proof, Theorem 3](preprints/join/9419aa0.pdf#page=5) · [Examples](preprints/join/)

**[020 · Exact decoding](formalizations/arithmetic/)**<br>
An odd divisor greater than one can be recovered from any nonempty initial segment of the reciprocal OR formula at any integer scale above the input. A full table of positive products is equivalent to its total and one product per direction.<br>
Lean [signature and inverse theorems](formalizations/THEOREMS.md#family-020)

**[020 · Linear-query reduction](families/020/)**<br>
For a *b*-bit product of two distinct odd primes, at most 9*b* answers to specified binomial divisibility questions recover a factor. The bound counts queries.<br>
[Written proof and finite tests](preprints/arithmetic/notes/02-linear-reduction.md) · [Cost bounds](preprints/arithmetic/)

### Ring geometry and shared constraints

**[One starting state for every path](preprints/reversible-reconstruction/2026-12-16/#9-application-to-finite-ring-constraints)**<br>
Labelled ring networks with at most three edges meeting at a junction encode the return counts. This statement concerns a given finite model of allowed moves. Its application to a real molecule depends on the adequacy of those choices.<br>
[Manuscript, Corollary 12](preprints/reversible-reconstruction/2026-12-16/universal-reconstruction.pdf) · [Lean proof](preprints/reversible-reconstruction/2026-12-16/lean/TetraStereo/Combinatorics/UniversalMolPortDoubling.lean#L27)

**[002 · Simultaneous cycle closure](families/002/)**<br>
With integer edge differences from 0 to 2, cycle tests guarantee common heights for every labelling exactly on finite simple graphs with no K₄ minor. For ranges 0 to *m* with *m* ≥ 3, the criterion is cyclic orientability.<br>
[Written proof, Theorem 4](preprints/overlap/9419aa0.pdf)

**[009 · Four sign changes](families/009/)**<br>
Near a strictly convex planar polygon with fixed side lengths, a bend pattern is possible exactly when all bends are flat or the nonzero signs change at least four times around the ring.<br>
[Written proof, Theorem 1](preprints/puckering/9419aa0.pdf)

**[010 · Five turns force a collision](families/010/)**<br>
On the ideal tetrahedral strip, the pattern − + + + − forces two sites to coincide. Releasing one sign gives 2, 4, 4, 4 or 2 embeddings in order, up to proper motions.<br>
Lean [`five_impossible`](formalizations/lean/TetraStereo/Combinatorics/HexagonStripThreshold.lean#L47) and [`release_counts`](formalizations/lean/TetraStereo/Combinatorics/HexagonOrbit.lean#L103)

**[011 · Common realization](families/011/)**<br>
An exact decision procedure checks whether one real assignment satisfies every constraint in a finite system of Boolean combinations of rational polynomial tests.<br>
Lean [`decideJoin_iff`](formalizations/lean/TetraStereo/Combinatorics/UniversalJoin.lean#L351) · [14-carbon example](verification/data/cyclotetradecane.json)

**[017 · Gluing local frames](families/017/)**<br>
Suppose the frames cover all labels and each label’s occurrences stay connected. Local distances fit together exactly when one choice of rigid alignments composes to the identity around every loop. Distinctness needs a separate check.<br>
Lean [`gluing_iff`](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPathGluing.lean#L62)

### Motion and configuration spaces

**[003 · Six-vertex motion classification](families/003/)**<br>
For labelled simple graphs on six vertices, spatial-graph homology and ordered hexagon types decide collision-free motion with straight edges of variable length.<br>
[Written draft](manuscript/original/manuscript.pdf) · [486,720 finite comparisons](families/003/#evidence-and-boundary)

**[006 · Motion under relabelling](families/006/)**<br>
Given a finite partition into connected cells and local path connectedness, graph reachability tests motion up to one permitted permutation of all labels.<br>
Lean [`motion_mod_relabelling_iff`](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/TetraStereo/Combinatorics/ConfigurationSpaceCells.lean#L112)

**[012 · Energy barrier dichotomy](families/012/)**<br>
For the specified polynomial model, one finite computable list covers every finite barrier strictly above both endpoint energies. A path at the limiting energy may fail to exist.<br>
Lean [`barrier_dichotomy`](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalCellLandscape.lean#L65)

**[013 · Simultaneous radial maxima](families/013/)**<br>
With side lengths in positive closed intervals and lower bounds from one vertex, a feasible ring can maximize all distances from that vertex at once. Crossings and coincidences are allowed.<br>
Lean [`radial_iff`](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalFlipRadial.lean#L77)

**[014 · Remote contact threshold](families/014/)**<br>
In the six-site example, raising a remote minimum squared distance from 48/25 to 2 blocks reversal while both endpoints remain feasible.<br>
Lean [`full_classification`](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalContactSafeReplay.lean#L79)

The [16-page motion paper](manuscript/original/manuscript.pdf) reports 28 components where a published lower bound gives 30. The [manuscript archive](manuscript/) includes a motion certificate for review and the [integrated draft](manuscript/integrated/manuscript.pdf).

### Measurement and reconstruction

**[Universal reconstruction of reversible moves](preprints/reversible-reconstruction/2026-12-16/)**<br>
For systems on $n$ states, words shorter than $2n^2$ suffice. Each test counts the starts that work for all its words. Section 5.3 explains why the bound from the optimal degree-five polynomial can be exceeded.<br>
[Manuscript, Theorems 1 and 6B](preprints/reversible-reconstruction/2026-12-16/universal-reconstruction.pdf) · [Verification guide](preprints/reversible-reconstruction/2026-12-16/verification.md)

**[007 · Disjoint cage completions](families/007/)**<br>
Two partial records each allow 20 of 40 graph configurations and share none. The tested InChI to SMILES conversion gives both the same string.<br>
[Lean partition](formalizations/THEOREMS.md#family-007) · [Software experiment](families/007/#what-disappears)

**[008 · Two four-note stencils](families/008/)**<br>
In the 24-step census, directed counts through triples leave six ambiguous pairs up to rotation and reversal. Two stencils separate all six. No single stencil suffices.<br>
[Finite census](families/008/#turn-each-chord-into-a-measuring-tool) · [Recording](experiments/) · [Three tests for 17 arithmetic shifts](families/008/ARITHMETIC.md)

**[015 · Sharp local thresholds](families/015/)**<br>
For complete distance tables in three dimensions, reflection-invariant tests need up to six labels. Adding handedness requests raises this to eight. Sharing all orientation signs lowers it to five.<br>
[Six Lean statements including sharp examples](formalizations/THEOREMS.md#family-015)

**[016 · Three-anchor completion](families/016/)**<br>
Given full rows from three noncollinear anchors and a feasible placement of distinct sites, *c* components of unresolved side choices require exactly max(*c* − 1, 0) more pair distances to determine the full table.<br>
Lean [`fixed_optimal`](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalPlaneAdaptive.lean#L80) for rational anchor data

**[018 · Counting optimal matches](families/018/)**<br>
For 2,048 ideal ring classes, all distinct pairs tie on best squared-distance error through eight bonds. The number of optimal assignments takes 97 values.<br>
[Finite search](families/018/#how-many-comparisons-identify-the-pattern) · [Lean recovery](formalizations/THEOREMS.md#family-018) assumes the transfer formula · [Counting with an unknown margin](families/018/ARITHMETIC.md)

**[019 · Sharp error multiplier](families/019/)**<br>
Twelve squared distances force a thirteenth in three dimensions. In this six-site example, a uniform error multiplier works for sufficiently small errors exactly when it exceeds 11.<br>
Lean [`works_iff`](https://github.com/graviterra/stereolib/blob/a03da418a67a4122d98554c581d9f0e74ff4c3f0/TetraStereo/Combinatorics/UniversalChoiceProbeSharp.lean#L15)

[Try the ring decoder](https://www.graviterra.org/stereolib#sl-counts) · [Check the rounded molecular distances](verification/#check-a-molecular-shape-after-rounding)

## Reading and reproducing the studies

- **Illustrated guides** · [Families 001–011](OVERVIEW.pdf) · [Motion and measurement, 012–019](GEOMETRY.pdf) · [Arithmetic, 020](ARITHMETIC.pdf)
- **Research library** · [91 archived Stereolib PDFs](preprints/) · [277 results, examples and questions in 23 subjects](catalogue/) with comparisons to earlier work
- **Verification** · [106 offline study packages](verification/packages/) · [Separate empty-simplex archive](preprints/empty-simplices/2026-12-15/reproduction.zip) · [Check a claim](verification/)

M. Reale, Ph.D., directed this research at Graviterra in collaboration with **ChatGPT Astra**. The [methods and credits](METHODOLOGY.md) explain how to assess each kind of evidence. The geometric results apply to the stated models. Experimental validation, independent peer review and historical priority are separate questions.

**Public edition · 15 December 2026** · [Edition history and corrections](HISTORY.md) · [Stereolib source snapshot](https://github.com/graviterra/stereolib/tree/a03da418a67a4122d98554c581d9f0e74ff4c3f0) · [Citation and permitted use](CITATION.md)
