# What the observations determine

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

This note accompanies the two second-revision manuscripts. The numerical examples use synthetic inputs. The results establish properties of mathematical observation laws, and do not validate molecular force fields or the accuracy of a particular simulation.

## What a position record can reveal

**A missing initial position.** For a free Langevin particle, knowing the starting position makes a single equal-split numerical position more informative about velocity than the full delayed exact phase trajectory. With both launch coordinates unknown these two experiments, even given the whole equal-split numerical record, are incomparable. In the more general split, the numerical experiment dominates the exact future precisely at the matching first shear and with divergent tail exposure. The proof constructs the exact integral-equation solution from the supplied Brownian process, proves its transition law and constructs the independent continuation at deterministic time. The delayed trajectory includes the state at the cut. The proof uses coordinate observations of a continuous path. See `Missing.OU.known_strict`, `incomparable`, `classification` and `power_tail` in `SplitMissing`.

**A common boost.** In mass-weighted coordinates, project the Brownian bath onto a known direction and its perpendicular space. The two processes are independent. Translation invariance along the boost lets us add the longitudinal motion to the transverse solution. The first numerical position has a known force offset, so no zero-total-force condition is needed. One numerical position strictly dominates the delayed phase path. Centering removes all dependence on the boost. See `Boost.Cluster.molecule` for the normalized units and measurable solution hypotheses.

**Lost positions.** To simulate the null sets after erasing a finite set of frames, replace a finite position prefix by independent normal vectors. Filling the holes with zero changes the initial midpoint by a sum of differences from the force maps evaluated at zero. That constant needs to be restored to read the residue in Theorem A.3. The projected residue law gives exactly the absolute continuity and singularity relations of the reported laws. Discarding a single frame whose map is bi-Lipschitz onto erases all infinite-record distinctions in measure class. The harmonic resonance gives the opposite conclusion. See `Split.Storage.erasures`, `errors`, `one_frame`, `subset`, `baoab` and `resonance`. Comparisons of null sets allow different probabilities for the same event.

**Finite weighted width.** `Budget.decode` works on the same bath event for every launch and every allowed report. A causal sensor uses only a finite true prefix and the common auxiliary randomness to produce a report prefix. For distinct midpoints, assumed absolute continuity would improve a uniform upper bound for a signed coordinate of the prefix correction by a fixed amount. Repetition contradicts boundedness. For admissible cells, a nonzero interior difference absorbs a sufficiently small tail. Thus a report shared by both full-measure images forces membership in the union of finite difference sums. Lusin separation converts disjoint images into a Borel separator. The converse uses a shared suffix after matching the corrected levels. With divergent weighted width, the available displacements accumulate without bound almost surely. See `Device.singular_iff` and `Device.unlimited`.

**The endpoint matters.** For scalar observations each positive-width cell contributes an open interval of differences. A nonzero displacement can be matched if and only if some finite partial sum of oscillations is strictly larger than its absolute value. At a finite positive radius this excludes even equality. In the visible regime the two reported laws are then singular. For the polynomial schedule of Corollary A.2, exact visibility includes p = 1/2, while the rounded laws at s = 1+p are already equivalent. See `Device.scalar_union`, `scalar_singularity` and `polynomial`.

**Random timing.** On one event the positive and negative excursions both cross arbitrarily high multiples of the square-root scale. The proof uses independence, bounded increments and a positive variance. The upper estimate at every larger power follows from exponential tails. These estimates determine the storage classification for the whole family of meshes. `Width.WalkLaw.reporting` proves it for the three frame types. In the joint weak limit of precision and storage, `Width.physical_joint` assumes functional convergence of the clock and measurability. The proof derives uniform estimates on the summands from the physical coefficients, even if a finite number of early widths are zero.

**Matrix drifts.** The new matrix proof works with arbitrary known Borel kicks and invertible second drift and noise matrices in a finite-dimensional Euclidean space. The triangular observation map has a measurable inverse. In the recovered bath the displacement of row $i$ is an inner product with a known signed vector $t_i$. Adding a unit penalty to the finite information form gives a resolvent $C_F$ for each finite set of rows. If $F$ is contained in $G$, the squared norm of $(C_G-C_F)v$ is bounded by the drop of the scalar quadratic form. The limit exists for arbitrary increasing exhaustion, even with singular or noncommuting drift matrices. The range of the limit consists exactly of finite-energy shifts. Orthogonal directions therefore have estimated noise variance tending to zero. Subsequences for an orthonormal basis give one Borel decoder valid simultaneously for all launches. The proof only needs this subsequence conclusion. See `Ridge.range_iff`, `Ridge.project` and `MatrixLaunch.Model`.

**Rotating drifts.** `Turn.rotating` controls the alignment error for fourth-power summable turns. `Turn.persistence` derives the exponent from independent relative signs, including deterministic persistence and alternation. The full inverse can grow exponentially. The inverse followed by the observable linear functional grows only at the reciprocal rate of the reference signal. This estimate controls the cumulative effect of recording errors. `Joint.physical` proves convergence of the normalized kick correction for every noise sequence and every allowed report under the finite-width condition. In the Gaussian visible regime, `Joint.gaussian` gives one measurable decoder of the corrected level for all those reports. For irregular kicks, increasing the bandwidth slowly makes every bounded shift small relative to that bandwidth. The accumulated weight still diverges by a telescoping logarithmic bound. A single local test then suffices. `Robust.nonlinear` proves this given convergence on compact tests and a Taylor estimate with nonzero limiting derivative. For the explicit two-sided power density, `Cusp.scaled_limit` and `Cusp.witness` supply the analytic inputs. The test also detects a true jump when the exponent equals one. `Cusp.full` covers zero rows and signals without decay. `Joint.cusp` reads the corrected level on a single bath event for all admissible reports.

**Vector recovery.** The directions of finite cost form a subspace. For independent power-law noise with bounded Gaussian smoothing, `Directions.recovery` gives one Borel decoder on a common event, without a bound on the design rows. This proves singularity outside that subspace. For independent positive densities `Affinity.dichotomy` gives the product test. For the specified independent noise, `Cusp.classification` proves both directions, including equivalence for finite-cost differences. `Cusp.smoothed` and `direct_phase` give the exact scalar thresholds including equality. Finite-sample estimation rates and the comparison of the projected cell and suffix laws still have written steps.

**Why repetition gives a uniform bound.** For the two-sided density with exponent strictly between zero and two, unequal rates at exponent one, and smoothing s in [0,1], let e be the lesser of the shift cost and one. The squared Hellinger distance is bounded above and below by positive constants times e for every real shift. To prove the lower bound, suppose there were shifts with ratios of distance to e smaller than 2 to the power −n. Repeat row n independently floor(1/e) + 1 times. Each block contributes between one and two units of capped cost. Recovery now separates the two launches perfectly, while the summable deficits imply equivalence. The contradiction gives the uniform constant. For the upper bound mark part of each draw according to its distance from zero. Translate the power-law component on marked draws and the Gaussian component on the rest. Both operations translate the sum by the desired amount. See `Amplify.bound`, `Cusp.risk_bound`, `pair_upper`, `hellinger_global` and `finite_records`. The standalone density estimates take a normalized probability law as input. In the observation theorem the prescribed marginals supply normalization.

## When to stop saving frames

Under symmetric calibration, take bounded centered iid log ratios of variance $v>0$. In units of $L^2/v$, the limiting expected lengths are as follows.

| Quantity | Limit |
|---|---|
| Earlier of the two retrospective records | 1/6 |
| Either specified retrospective record | 1/3 |
| Later of the two retrospective records | 1/2 |
| One online certificate, or both | 1/2 |

The online premium of 3/2 is a ratio of expectations. The hindsight calculation uses the cubic $D^3-rD^2$ in the drawdown from the running maximum. Its drift gives a stopped occupation sum. Two future-exit tests turn that sum into the expected number of steps saved by hindsight. The result applies to asymmetric centered increments. It needs no prior Brownian convergence of times. The stopping rule sees only the past and independent randomization, with the next ratio independent of what has been revealed.

- `Depth.retrospective_iid`, `costs_iid` and `Online.opposite` prove the means, reliable-rule bound and discrepancy in L¹.
- `Depth.Online.stopping_law` proves the joint weak limit for any finite list of fractions from the functional clock invariance principle. The lower bounds for the coordinates and convergence of their summed means suffice. The limiting Brownian process may live on another space.
- `Depth.Online.saturation_law` treats the retained information, certificate and gain together at a fixed positive scaled time and a fixed positive amplitude divisor. It uses the same clock input. In particular it does not derive the functional central limit theorem from iid assumptions within this library.

## Crossings under common noise

In the finite diagonal spectral experiment, the standardized error is the inner product of a unit vector and one Gaussian draw. Every covariance with the vector at zero is strictly positive. Translating in that direction moves the minimum on any compact interval strictly upward. The zero-minimum event therefore has disjoint translates and is null. The maximum gives the other sign. Passing through rational intervals rules out every touch without a sign change, on one common full-measure event.

This gives an elementary proof of the crossing integral. Mesh counts are bounded by the number of distinct zeros, and any finite set of interior zeros is eventually detected. The two bounds and Fatou's lemma give the expectation without assuming finiteness or nested meshes. The one-edge disagreement probability is the angle divided by $\pi$. Its local rate is $\sqrt{D(1-D)}/\pi$. See `Spectral.Experiment.rice` and `count_finite`. The model assumes a nonzero load, positive eigenvalues and the diagonal representation.

**From a clock to ordered roots.** `Profile.Block.ordered_roots` takes a continuous limiting path, convergent clock approximations, long horizons and the stated strict record inequalities at the finitely many proposed turns and everywhere between them. The proof derives the exponential estimates from sampled extrema and assembles the compact cover. It proves that eventually the ordered roots exhaust the entire set, have the prescribed signs and have slope derivative of magnitude at least 1/8. Their rescaled locations converge, as do both integrated counts. The hypotheses include the absence of turns at the two endpoints.

**Crossings inside a switch.** In each matching finite spectral experiment, `Experiment.rotation_mse` bounds the expected squared error at every interior point when its standardized velocity error is approximated by a rotation of the two observed endpoint errors. The bound is uniform in the point. It does not take the expectation of a supremum. `missed_switch` bounds the probability that more zeros occur than the endpoint signs detect. Given the three intervals of strict records and a matching spectral representation, `SwitchTable.crossing` obtains an interval on which this probability vanishes, the sign disagreement probability tends to one half, and a single bound on all the pointwise mean squares tends to zero. The ranks may grow.

In the Brownian limit, one independent normal sequence labels the intervals between switches. Adjacent switches share one normal. Consecutive blocks share their boundary label. Knowing the initial sign and the changes determines the sign word bijectively, so the changes are independent fair bits. `Spectral.Arc.thinning` proves the joint product of the retained and discarded Poisson masses on every finite range partition, conditional on the original history at its first positive range. `offset_cdf` and `offset_density` give the conditional displacement of a retained crossing. Adjacent offsets need not be independent. These two results concern the limiting labels. One must still prove the record inequalities almost surely for the Brownian path, establish the measurable joint transfer to randomly marked roots and connect the full molecular crossing process, including infinite records, to these estimates.

## What a drift reveals

The sign decision uses a single curve event for all positive magnitudes. `Wiener.Process.drift_sign` derives the optimal test on an actual drifted Brownian history, and `drift_sign_transfer` transfers its error to the molecular bit under weak clock convergence and a long horizon.

For positive drifts, stopped likelihoods give equivalence of the entire upper-curve laws. Comparing drift $x$ with $2x$ bounds the terminal deficit and last switch. This yields the final affine leg and the exact infinite product in `Process.curve_likelihood`. There is a converse. From the likelihoods $L_x,L_{2x}$ relative to a positive base drift, the quotient $2 L_x/L_{2x}$ equals
$$
 e^{xS}\prod_j \cosh(xR_j).
$$
The samples at $x=1/(n+1)$ determine an entire function. The closest positive imaginary zero has height $\pi/(2R_1)$. Removing this factor and repeating recovers the ordered turns. A Borel embedding theorem supplies a measurable decoder. `Process.sufficiency_iff` gives both implications for likelihood factorization. Each drift may have its own exceptional null set.

The first ultimate minimum time is a retrospective variable. `Process.minimum_law` gives its conditional distribution given the entire curve as the sum of independent exponential variables on a product space. The zero-index dummy term contributes zero. `minimum_joint` gives the joint Laplace transform with the shortfall. `pair_density` and `pair_fisher` establish information $3/(2x^2)$ for the curve together with that time. `offset_fisher` gives $1/x^2$ for the terminal shortfall. The stopped path through its first ultimate minimum has the same information as the pair, by `minimumPath_fisher`.

**Choice of reference.** `Process.observed_root_derivative` proves norm differentiability in the observed L² space of the square root of the likelihood relative to any positive reference drift. `Process.fisher_metric` shows that four times the squared derivative norm is the information of the curve. The proof first uses a smaller reference drift and then changes the reference by a square-root density isometry.

**Information lost with the time.** For positive drift x the mean switch density is $x^2r/\sinh^2(xr)$. Integrating the individual curvatures gives the expected negative curvature for the curve. Independently, the conditional transform identifies the curve score as the conditional expectation of the joint score. Dropping the time loses $x^2$ times the expected conditional variance of that time. This variance is $(4/3-\zeta(3))/x^4$, so the information remaining in the curve is $(\zeta(3)+1/6)/x^2$. See `Process.campbell`, `curve_fisher_curvature`, `average_variance` and `curve_fisher`.

**Resolution.** One generic exact reading identifies the finite binary clock. When the squared log scale divided by record length tends to zero, a single such value permits asymptotically accurate simulation of the drifted curve. The best comparison error in the other direction tends to one. See `Resolution.exact_reading`. For noisy panels a finite partition by quantized likelihoods gives a different simulation. Draw a reference-drift curve conditional on the estimated cell. A coupling that consistently reads each fixed coordinate, uniformly over the drifts, suffices for `Wiener.Panel.joint.reverse`. For panels sampled directly on the Brownian curve, `Panel.ideal_mesh` gives both directions at the stated grid spacing and noise. `Panel.noisy_equivalence` transfers both limits to any experiment uniformly close in total variation. `Panel.blur_tv` controls the variation between two Gaussian panels with deterministic coordinate errors. For independent binary signs of mean δ/L with 1 ≤ δ ≤ 2, `Panel.molecular_tv` uses a stopped likelihood ratio at adjusted drift L atanh(δ/L). The resulting uniform total variation bound at horizon L³ is of order L^(−1/4) log L. With at least L³ steps, `Panel.two_resolutions` proves both limits for one generic exact reading and both limits for the noisy molecular panel. No functional clock convergence hypothesis is needed for this result.

## Verification

This package contains 795 local Lean 4.28.0 modules. Of these, 318 are unchanged from the preceding response package. The outer audit covers 794 imports and 6,833 theorem entries. The count includes private and generated declarations. The audit rejects local axioms and any theorem dependency beyond `propext`, `Quot.sound` and `Classical.choice`. The final module is itself included in the separate kernel replay.

The earlier README is retained as `previous.md` for the 318-module archive. Verification files whose names start with `current` document the present release. The proof archive includes the exact source, selected build plan, audit log, replay lists, output and source digests. Checks used an existing dependency cache. They are local Lean checks. The four permanent Palomar records below concern specific standalone Lean 4.37.1 proofs only.

- [Poisson switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) covers the conditional count from a Brownian process.
- [Prediction from switches](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) covers the three centered forecasts and variance reductions.
- [Exact launch](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1) covers the position-law classification.
- [Two scales](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) covers the joint Fisher information limit at two noise levels.

[Maintained audit source](https://github.com/graviterra/stereolib/blob/6da24d1c2e2551888d7de4f39a2ce26789474900/TetraStereo/Engine/RingRotorSplitRecordAudit.lean) · [Coverage of all numbered results](https://github.com/graviterra/mathematics/blob/main/preprints/split-langevin/2026-12-22/revision-2/claims.md)

### Reproduction

Read `BUILDING.md` for the workstation safety rules before building. Its full-repository examples assume a larger checkout. Extract the ZIP in a new, standalone directory. The helper selects tracked files, so initialize a local Git index there first. Use the pinned toolchain and Mathlib cache. The following Linux commands require user systemd scopes and cgroup v2. They check the exact import selection before starting a bounded build. If a process-tree limit cannot be established, stop before building.

~~~sh
set -euo pipefail
sha256sum -c --quiet SHA256SUMS
git init -q
git add -f -- TetraStereo
module=TetraStereo.Engine.RingRotorSplitRecordAudit
helper=tools/build_lean_project_bounded.py
python3 -B "$helper" --check --project-root . --module "$module" > extracted.plan
diff -u verification/current.plan extracted.plan
proof_scope() {
  systemd-run --user --scope --expand-environment=no \
    --property=MemoryMax=6G --property=MemorySwapMax=0 bash -ec '
      group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
      test "$(cat "$group/memory.max")" = 6442450944
      test "$(cat "$group/memory.swap.max")" = 0
      exec "$@"
    ' _ "$@"
}
proof_scope python3 -B "$helper" --project-root . --module "$module"
proof_scope bash -ec '
  export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD/.lake/build/lib/lean"
  for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
  done
  while read -r module; do
    leanchecker -v "$module" </dev/null
  done < verification/current.imports
' > fresh.log 2>&1
diff -u verification/current.imports <(sed -n 's/^replaying //p' fresh.log)
~~~

The software is distributed under Apache 2.0 and the original writing under CC BY 4.0. Third-party works retain their respective terms.
