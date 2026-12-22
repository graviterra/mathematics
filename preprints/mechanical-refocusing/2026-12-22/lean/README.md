# Mechanical refocusing and the forces a ring can hide

Michael Reale, Ph.D. · Graviterra · [Hexagon 2612.06111v1](https://hexagonmath.org/2612.06111v1) · [Proof map, pp. 71–73](https://hexagonmath.org/pdf/2612.06111v1#page=71)

This is the Lean 4.28.0 study for the published article. The [standalone Lean 4.37.1 comparison](https://github.com/graviterra/mathematics/tree/6016201bbfcf3d09fe17473037be01ce8abfa77d) checks the generic graph-rank part of Theorem E5a. The remaining results in this archive have their own local replay records.

[Proof guide](#where-to-start-inspecting) · [Check the files](#audit-the-extracted-bundle-without-compiling-lean) · [Bounded reproduction](#optional-bounded-reproduction) · [Source hashes](verification/replay.sha256) · [Replay log](verification/replay.log)

The original research snapshot `refocusing-rigidity.zip` has SHA-256 `65818c5619af82bfc973d22d5ed812ceb029dff66aca706e13bc8f010111813e`. This distribution preserves its Lean files, pinned project configuration, build helpers and verification records byte for byte. It omits the superseded manuscript and parent project instructions. The guide and package manifest describe this distribution. Use the Hexagon article for page references and attribution.

Michael Reale directed the research. ChatGPT Astra and collaborating AI agents developed the mathematical arguments and Lean proofs and drafted the article. OpenAI Codex agents helped review and prepare the publication. The software is distributed under the [Apache License 2.0](LICENSE). The article and original exposition are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## What was verified

The package contains **691 local Lean modules**. The 609 study files have 2,447 invocations of `assert_kernel_only`, including checks of definitions. The other 82 modules are local dependencies. The bounded helper preflighted the combined selection and completed a final pass using cached compiled objects. All 691 sources matched the checked working copies byte for byte.

This revision compiled and replayed **94 new modules** with Lean 4.28.0 and its `leanchecker -v`. The five batches were `r7-smooth` (22), `r7-mixed` (12), `r7-criteria` (16), `r7-graphs` (37) and `r7-joint` (7). They contain 338 new kernel-only checks. The 597 earlier modules match the preceding `refocusing-proofs.zip` archive, SHA-256 `a21154b379d470577d0f7f2a2d132e61e3197bd266371d2923398b61d2ceb348`. We carried forward its replay record and verified its source manifest, now `verification/prior.sha256`. A previous revision also replayed eight central modules separately, including the sharp order and examples. See `verification/key.order` and `verification/key.log` for that earlier check.

The archive records the combined build in `verification/union.plan` and `verification/union.log`. The selected topological order is `verification/order`. The lists in `verification/batches/` give the separate replays. The cumulative log contains each selected module exactly once, with the 597 earlier lines followed by the five new batches in the order above. The new raw replay logs are under `verification/current/`. Each new build and replay ran with an enforced aggregate limit of 6 GiB and zero swap. The checker loaded the pinned external imports as dependencies. The archive omits third-party caches and compiled objects.

## Inspect the main results

The common namespace starts with `TetraStereo.Engine.RingSaddle.Passage`. The parameter in `SamePositionsOrder m` counts orders after the first three. Order $4r+3$ therefore uses `m = 4*r`. The input is a family of derivatives in all directions at the coincident resting origin. The top three strips permit up to three initial-velocity slots. This experiment retains initial-state control.

* [Multi.positions, certify and identify](TetraStereo/Engine/RingRotorRefMultiResult.lean) give the full report equivalence and identify every active scale and its total weight. Only the reference carries a numerical cap. The dictionary is finite with pair tests into a nontrivial real inner product space. The linear backgrounds are symmetric. The common schedule has a nonzero member. Distinct inverse squared scales index the atoms, with duplicate radii combined. [Multi.Valid](TetraStereo/Engine/RingRotorRefMulti.lean) checks the actual spring radius and displacement map on every included atom.
* [MultiSeries](TetraStereo/Engine/RingRotorRefMultiSeries.lean) and [MultiRay](TetraStereo/Engine/RingRotorRefMultiRay.lean) construct the smooth remainders at all orders. [Cubic.order_terms](TetraStereo/Engine/RingRotorRefOrderTerms.lean), [Cubic.order_radial](TetraStereo/Engine/RingRotorRefOrderRadial.lean) and [Split.radial_zero](TetraStereo/Engine/RingRotorRefRadial.lean) give the lower coefficients and a positive integral at the last order. The argument uses a differentiated switching-time formula, permitting silent terms. [Multi.recover](TetraStereo/Engine/RingRotorRefMultiRecover.lean) applies the moment test. [MultiBalance](TetraStereo/Engine/RingRotorRefMultiBalance.lean) counts only nodes with excess reference mass.
* [Sharp.sharpness](TetraStereo/Engine/RingRotorRefSharpResult.lean) constructs inequivalent four-site rings for every positive cap. It includes equality of the full phase derivatives through $4r+2$, failure of the restricted position test, different position derivatives at $4r+3$, equality from rest through $4r+4$ and unequal observations at the singleton schedule $2π$. [Grids](TetraStereo/Engine/RingRotorRefMultiGrids.lean), [physical parameters](TetraStereo/Engine/RingRotorRefSharpModel.lean), [cancellation](TetraStereo/Engine/RingRotorRefSharpCancel.lean) and [reversal](TetraStereo/Engine/RingRotorRefSharpStill.lean) supply the construction. One inverse squared radius is absent from the entire other ring.
* [Multi.positions_signed](TetraStereo/Engine/RingRotorRefMultiCrossing.lean) and [Sharp.signed_sharp](TetraStereo/Engine/RingRotorRefMultiDegrees.lean) establish E4. Each pair has a monic degree-$n$ polynomial given by a list of real roots. It must sign rival minus reference, allowing zeros. All positive degrees are sharp.
* [Pointwise span](TetraStereo/Engine/RingRotorRefOrderPointBound.lean), [constant shifts](TetraStereo/Engine/RingRotorRefOrderPointFixed.lean) and [simultaneous readings](TetraStereo/Engine/RingRotorRefOrderPointSimultaneous.lean) cover B4's gradient-rival statement and B4a. [Radial.cross_limit](TetraStereo/Engine/RingRotorRefRadialExtra.lean) proves the scaled-limit identity underlying Lemma 9 under the full scaled-remainder hypothesis.

## Additional formal results

The module links below refer to the Lean sources. A condition on a matrix, graph, return or finite data set is part of the theorem. Read it along with the conclusion.

### From reports to an experiment

* **B4 and B5.** [RouteSpring](TetraStereo/Engine/RingRotorRefRouteSpring.lean) proves the static pointwise test and its exact two-block lattice formulation. The mixed realization keeps the nonlinear terms fixed and changes a symmetric background. [ClockRecovery](TetraStereo/Engine/RingRotorRefClockRecovery.lean) recovers the closed absolute duration set against even a potential rival, given a nonzero reference time, a nonzero active displacement and compact reference durations with empty interior. [ClockFifth](TetraStereo/Engine/RingRotorRefClockFifth.lean) supplies the resting derivative criterion. [SupportFourth](TetraStereo/Engine/RingRotorRefSupportFourth.lean) proves the fourth-order obstruction. [CyclesTickets](TetraStereo/Engine/RingRotorRefCyclesTickets.lean) gives the redundant-duration examples.
* **S3 and G.** [RouteExact](TetraStereo/Engine/RingRotorRefRouteExact.lean) identifies actual reachable endpoints for arbitrary schedules. [SurveyRoutes](TetraStereo/Engine/RingRotorRefSurveyRoutes.lean) transfers this to closed tickets and proves the potential graph formula. [SurveyCompression](TetraStereo/Engine/RingRotorRefSurveyCompression.lean) proves the equivalence for analytic split systems on a common schedule containing a nonzero time. The formal proof needs antipodal reachability only on the recovered resonant space.
* **G1.** [SurveyFinite](TetraStereo/Engine/RingRotorRefSurveyFinite.lean) proves the projected displacement alternatives and the spanning criterion. [SurveySharp](TetraStereo/Engine/RingRotorRefSurveySharp.lean) constructs two actual oscillator fields that defeat any nonspanning set at time $\pi$. The adaptive reading of the lower bound uses the transcript argument on page 62.
* **G2 and G3.** [SurveyTime](TetraStereo/Engine/RingRotorRefSurveyTime.lean) and [SurveySchedule](TetraStereo/Engine/RingRotorRefSurveySchedule.lean) give a finite deciding set for every fixed split reference against all complete $C^1$ conservative rivals. [SurveyPrime](TetraStereo/Engine/RingRotorRefSurveyPrime.lean) proves there is no uniform cardinality bound even for the fixed unit oscillator. [RouteExtrapolate](TetraStereo/Engine/RingRotorRefRouteExtrapolate.lean) proves that the additional times need only linear readings. [SurveyJets](TetraStereo/Engine/RingRotorRefSurveyJets.lean) chooses the finite set before quantifying over the rival and combines both reductions with E2 and E4.

### Which graphs allow the change?

* **D4 and D8.** [StressSurvey](TetraStereo/Engine/RingRotorRefStressSurvey.lean) proves global, patch and germ tests from projected incidence rows with zero stress kernel. [StressForest](TetraStereo/Engine/RingRotorRefStressForest.lean) proves global and patch recovery under the bipartite and cut hypotheses. [StressRankCount](TetraStereo/Engine/RingRotorRefStressRankCount.lean) proves the dimension bound from isolating cuts and paths to a root set. Choosing one root per component of a spanning forest supplies these data. [StressRankCycle](TetraStereo/Engine/RingRotorRefStressRankCycle.lean) proves parallelism and simultaneous removal of chords obstructed by a degree-two chain.
* **D5.** [GraphClassify](TetraStereo/Engine/RingRotorRefGraphClassify.lean) proves both sharp graph classifications in `Network.classification` and `Twin.classification`. The constructions for [complete graphs](TetraStereo/Engine/RingRotorRefGraphComplete.lean) and [complete bipartite graphs](TetraStereo/Engine/RingRotorRefGraphTwinResult.lean) allow arbitrary positive masses.
* **D6.** [GraphCriterion](TetraStereo/Engine/RingRotorRefGraphCriterion.lean) includes the affine offset and the spectral test. [Network.duration](TetraStereo/Engine/RingRotorRefGraphResults.lean) and [finite_product](TetraStereo/Engine/RingRotorRefGraphPolynomial.lean) prove the finite cutoff and the product of shifted operators for a linked bipartite network with an active edge and a schedule generating a grid of positive spacing.
* **D7.** [Network.active and Network.noncomplete](TetraStereo/Engine/RingRotorRefGraphResults.lean) prove generic recovery with fixed masses under independent atomless sigma-finite stiffness measures. The [pencil argument](TetraStereo/Engine/RingRotorRefGraphPencil.lean) also works on a [doubled space](TetraStereo/Engine/RingRotorRefGraphGeneric.lean) to rule out countably many nontrivial spectral ratios. [StressMissing](TetraStereo/Engine/RingRotorRefStressMissing.lean) excludes stresses at a missing rectangle under two injective restrictions.

### Which derivatives and which errors?

* **E3 and E4.** [FourierExact](TetraStereo/Engine/RingRotorRefFourierExact.lean) proves exact first differences at $4r+3$ with one free input and $4r+5$ from rest in the grid family. [FourierNinth](TetraStereo/Engine/RingRotorRefFourierNinth.lean), [FourierRatios](TetraStereo/Engine/RingRotorRefFourierRatios.lean) and [FourierEnvelope](TetraStereo/Engine/RingRotorRefFourierEnvelope.lean) check the special values, recovery of the order from the coefficient pair up to common amplitude, and the limiting relative coefficient $9/512$. [TransportOrientation](TetraStereo/Engine/RingRotorRefTransportOrientation.lean) proves the extra degree obstruction for alternating samples ending in a loss. [StabilityCount](TetraStereo/Engine/RingRotorRefStabilityCount.lean) proves the exact degree after deleting zero differences and the resulting observation test in `degree_iff` and `E4_counted`.
* **E5, E5a and Lemma 9.** [ModalResult](TetraStereo/Engine/RingRotorRefModalResult.lean) proves the two derivative tests under the stated rank conditions. The symmetric linear backgrounds can differ. [ModalQuantitative](TetraStereo/Engine/RingRotorRefModalQuantitative.lean) includes the $19/480$ bound. [ModalGraph](TetraStereo/Engine/RingRotorRefModalGraph.lean) and [ModalCertificate](TetraStereo/Engine/RingRotorRefModalCertificate.lean) give graph and frame certificates. [ModalPolynomial](TetraStereo/Engine/RingRotorRefModalPolynomial.lean) proves the polynomial criterion and density from a simple-spectrum witness. The witnesses include leaf orderings and [cycle](TetraStereo/Engine/RingRotorRefModalCycle.lean) and [matching](TetraStereo/Engine/RingRotorRefModalMatching.lean) extensions subject to the stated conditions.
* **E5a on every connected simple graph.** [Network.witness](TetraStereo/Engine/RingRotorRefWitnessResult.lean) shows that the edge Gram determinant is a nonzero polynomial. The proof uses [site tests](TetraStereo/Engine/RingRotorRefWitnessSite.lean), [zero-weight attachment](TetraStereo/Engine/RingRotorRefWitnessAttach.lean), [an explicit clique](TetraStereo/Engine/RingRotorRefWitnessClique.lean) and [graph induction](TetraStereo/Engine/RingRotorRefWitnessInduction.lean). [Network.robust](TetraStereo/Engine/RingRotorRefWitnessDense.lean) combines simple spectrum, a nonzero minor for the trace derivative and fourth-degree modal rank in every eigenbasis on one open dense locus of full measure for independent atomless $\sigma$-finite laws. [Network.detection](TetraStereo/Engine/RingRotorRefWitnessPhysical.lean) proves both derivative tests on the actual spring edges.
* **Prescribed time and sharpness.** The [trace map](TetraStereo/Engine/RingRotorRefWeightTrace.lean), [Newton identities](TetraStereo/Engine/RingRotorRefRigidityNewton.lean) and [frequency construction](TetraStereo/Engine/RingRotorRefWeightReturn.lean) give [Network.prescribed](TetraStereo/Engine/RingRotorRefWitnessSpatial.lean) in any finite spatial dimension. The return is linear on internal modes, with [free drift](TetraStereo/Engine/RingRotorRefWeightSpatial.lean) of the center of mass. [Network.optimal](TetraStereo/Engine/RingRotorRefRigidityOptimal.lean) fixes positive effective weights at a given $h>0$ before choosing the cap or the marked edge. [Physical springs](TetraStereo/Engine/RingRotorRefRigidityBonds.lean) with $0<\ell<a$ and zero background realize [two profiles](TetraStereo/Engine/RingRotorRefRigidityAlternate.lean). Full phase derivatives agree through $N-1$ at every nonnegative duration. At the singleton schedule $h$, the restricted test fails and the reports differ. Here $N=4r+1$ for two caps and $N=4r+3$ for one. The notation `Measured (N-1)` includes one differential and reaches total order $N$. The specific numerical comparison in Figure 5 is a separate example.
* **E6 and E7.** [Transport](TetraStereo/Engine/RingRotorRefTransport.lean) proves the transport bound for finite positive masses with the infimum over finite plans. [TransportSharp](TetraStereo/Engine/RingRotorRefTransportSharp.lean) gives the sharp binomial constant. [TransportEnd](TetraStereo/Engine/RingRotorRefTransportEnd.lean) proves both normalized bounds under a [bounded triangular response](TetraStereo/Engine/RingRotorRefTransportStable.lean), including a separate last positive row in the one-sided case. [TransportSpacing](TetraStereo/Engine/RingRotorRefTransportSpacing.lean) proves the moment exponent obstruction on small spacings. [StabilityFormula](TetraStereo/Engine/RingRotorRefStabilityFormula.lean) and [StabilitySmooth](TetraStereo/Engine/RingRotorRefStabilitySmooth.lean) derive the response estimates for the mechanical flow, using smooth interpolation on a bounded set. [StabilityRate](TetraStereo/Engine/RingRotorRefStabilityRate.lean) proves `E7_two`, `E7_one` and `E7_sharp` for the specified modal readings with common linearization and the stated rank, mass and node bounds.
* **E7, mixed graph readings.** [Ordinary Taylor coefficients](TetraStereo/Engine/RingRotorRefMixedRateTaylor.lean), [mechanical response](TetraStereo/Engine/RingRotorRefMixedRateFormula.lean) and [inversion](TetraStereo/Engine/RingRotorRefMixedRateRank.lean) give [MixedRate.E7_two and E7_one](TetraStereo/Engine/RingRotorRefMixedRateGraph.lean). Only $x_a^{2j}x_c^2$ is required at index $j$, with a pure power when $a=c$. The impulse and output share mode $b$. The last one-sided row uses $a=b=c$. With fixed linearization, bounded nodes and masses, positive mass on the edge and a positive lower bound on rival mass there, the normalized distances have exponents $1/(2r-1)$ and $1/(2r)$. For two caps the bounds on the atom count need only hold on the target edge. For one cap the reference bound applies on all edges. [Physical.rates](TetraStereo/Engine/RingRotorRefRigidityRates.lean) gives a common constant. At a [prescribed complete return](TetraStereo/Engine/RingRotorRefMixedRateNetwork.lean), the [velocity derivative](TetraStereo/Engine/RingRotorRefMixedRateVelocity.lean) has input $(0,-f_b)$ and all tested modes are internal. These are errors in measured coefficients. No extraction guarantee from noisy raw endpoint reports is asserted.

### Returns to rest

* **S1.** [selected_iff](TetraStereo/Engine/RingRotorRefSupportListed.lean) proves the one-velocity test for arbitrary spectra when the union of supports has at most two scales per pair. At cap two, use pure position orders 1, 3, 5, 7, 9 and one velocity with 0, 2, 4, 6 position slots at one nonzero lag. Only first differentials are required elsewhere. [SupportKernel](TetraStereo/Engine/RingRotorRefSupportKernel.lean) first shows that the discrepancy vanishes on the impulse kernel. [CyclesRay](TetraStereo/Engine/RingRotorRefCyclesRay.lean), [CyclesCoeff](TetraStereo/Engine/RingRotorRefCyclesCoeff.lean) and [SupportEliminate](TetraStereo/Engine/RingRotorRefSupportEliminate.lean) finish the coefficient argument without dividing by a modal response. [S1_counterexample](TetraStereo/Engine/RingRotorRefStabilityCounter.lean) gives the nonlinear triangle obstruction for launches from rest.
* **Larger finite unions.** For a union cap $n$ and $d=2n+1$, [data_iff](TetraStereo/Engine/RingRotorRefSupportProfiles.lean) gives pure derivatives through $d+4$, one free input through $d+2$ and two through $d$. The second input can be dropped if the chosen lag has zero linear impulse.
* **S2, scalar.** [prepare](TetraStereo/Engine/RingRotorRefStabilityPrepare.lean) reduces closed reports to scalar dynamics for a split reference with stationary origin and a unit reversing mode spanning the resonant space. The rival needs a differentiable potential. [CyclesGrowth](TetraStereo/Engine/RingRotorRefCyclesGrowth.lean) gives the growth estimate. [CyclesTurn](TetraStereo/Engine/RingRotorRefCyclesTurn.lean) and [Quarter.grid](TetraStereo/Engine/RingRotorRefSupportGrid.lean) derive turning and time quantization even when motions need not be unique. [StabilityAction](TetraStereo/Engine/RingRotorRefStabilityAction.lean) and [harmonic](TetraStereo/Engine/RingRotorRefCyclesScalar.lean) finish the action and rigidity proof. [reversing_line](TetraStereo/Engine/RingRotorRefCyclesReversing.lean) permits different schedules. [line_iff](TetraStereo/Engine/RingRotorRefCyclesLine.lean) gives the exact odd-frequency classification on a common grid.
* **S2, smooth vector case.** [SupportCoercive](TetraStereo/Engine/RingRotorRefSupportCoercive.lean) completes the antipodal action identity and the bound $4\|x\|^2\le \tau^2 V(x)$ for the normalized potential. [RoutePeriodExact](TetraStereo/Engine/RingRotorRefRoutePeriodExact.lean) gives the time grid for the isotropic linearization. [The phase volume law](TetraStereo/Engine/RingRotorRefVolumeLaw.lean) proves equality of sublevel volumes and integrated energies at every positive energy, using [momentum scaling](TetraStereo/Engine/RingRotorRefVolumeMomentum.lean), [supporting slopes](TetraStereo/Engine/RingRotorRefVolumeSlope.lean) and [the quadratic limit](TetraStereo/Engine/RingRotorRefVolumeScale.lean). [The antipodal arc bound](TetraStereo/Engine/RingRotorRefRigidityArc.lean) and [the strict gap argument](TetraStereo/Engine/RingRotorRefRigidityZero.lean) give [smooth isotropic rigidity](TetraStereo/Engine/RingRotorRefRigiditySmooth.lean), including the strict $9(\pi/\tau)^2$ curvature bound. [Antipodal.from_reports](TetraStereo/Engine/RingRotorRefRigidityReports.lean) starts from the split reference and equal reports on a common schedule with a nonzero lag. It assumes the entire resonant space is reversing and the closed time group is $\tau\mathbb Z$ with $\tau>0$. The rival is a complete conservative $C^1$ force. The conclusion includes the ambient force difference.
* **S2, unequal frequencies.** [signed_defect and signed_rigidity](TetraStereo/Engine/RingRotorRefRigiditySmooth.lean) compare the normalized potential against its quadratic part on the linearized energy ellipsoids. Either [nonpositive ellipsoidal means](TetraStereo/Engine/RingRotorRefVolumeAngular.lean) or [the inverse-Hessian trace bound](TetraStereo/Engine/RingRotorRefVolumeTrace.lean) supplies the sign needed for [unequal_reports](TetraStereo/Engine/RingRotorRefRigidityEllipsoid.lean). The volume identity alone does not assert unrestricted rigidity.
* **S2a.** [ModalAverageGlobal](TetraStereo/Engine/RingRotorRefModalAverageGlobal.lean) proves global linearity and the quadratic potential from completeness, an analytic force, a potential, [independent reflections of whole eigenspaces](TetraStereo/Engine/RingRotorRefModalAverageEigenspaces.lean), and one positive time at which all resting launches have zero terminal velocity. The proof derives equilibrium and the analytic expansion and closes by continuation. [ModalAverageMixed](TetraStereo/Engine/RingRotorRefModalAverageMixed.lean) covers central evenness for a scalar linearization and the two-block variant with specified opposite endpoint signs. Unrestricted anisotropic rigidity is open.

## Where to start inspecting

All paths in the following table link to source. The common namespace begins with `TetraStereo.Engine.RingSaddle.Passage`. Read theorem hypotheses along with conclusions.

| Statement | Declarations |
| --- | --- |
| Every attainable force difference | [Split.missed_eq and Split.saturate](TetraStereo/Engine/RingRotorRefModeRange.lean) · [quiet_eq_span](TetraStereo/Engine/RingRotorRefModeSpectrum.lean) |
| Time maps, sign data, stationary germs | [Split.generated_iff](TetraStereo/Engine/RingRotorRefModePhase.lean) · [Split.spectralData_iff](TetraStereo/Engine/RingRotorRefMatchSigns.lean) · [Split.germ_iff](TetraStereo/Engine/RingRotorRefGermPhase.lean) |
| One budget and the sharp destination bound | [finite_cloud and all_budgets](TetraStereo/Engine/RingRotorRefFiniteCloud.lean) · [sharp](TetraStereo/Engine/RingRotorRefLowerSharp.lean) |
| Active profiles under the pair tests | [PairTests.survey and germ](TetraStereo/Engine/RingRotorRefPairSurvey.lean) · [PairTests.classification](TetraStereo/Engine/RingRotorRefClassification.lean) |
| Single cycle and known masses | [SingleLoop.centered](TetraStereo/Engine/RingRotorRefRingLaw.lean) · [MassCycle.law and parameters](TetraStereo/Engine/RingRotorRefRing.lean) · [Local laws](TetraStereo/Engine/RingRotorRefVecRing.lean) |
| Restricted position derivatives | [SamePositions](TetraStereo/Engine/RingRotorRefPositionData.lean#L79) · [coefficient removal](TetraStereo/Engine/RingRotorRefPositionCoefficient.lean) · [PairTests.positions](TetraStereo/Engine/RingRotorRefPositionResult.lean#L33) |
| Order seven and launches from rest | [position_sharp](TetraStereo/Engine/RingRotorRefPositionSharp.lean#L51) · [velocity_necessary](TetraStereo/Engine/RingRotorRefStill.lean#L174) |
| Repeated velocity choices | [reciprocity](TetraStereo/Engine/RingRotorRefReach.lean) · [accessible_iff_unique](TetraStereo/Engine/RingRotorRefReachableObstruction.lean) · [compact_refresh](TetraStereo/Engine/RingRotorRefReachableCompact.lean) |
| Separate collision-domain theorem | [LJ.domain and identify](TetraStereo/Engine/RingRotorRefCentralNetwork.lean) |

The code uses [the project axiom check](TetraStereo/KernelOnly.lean). The replay used the Lean distribution. This is a local check within a single proof ecosystem. It does not establish independent verification by another kernel, review by external scientists, chemical applicability, historical novelty or stability under raw trajectory noise. Alternative arguments invoking the prior literature are included for comparison.

## Audit the extracted bundle without compiling Lean

Use Bash, Git, Python 3.11 or later and GNU coreutils. Run these checks from a newly extracted, standalone archive root. The `verification/` files are part of that archive. The repository's other proof projects are unnecessary. Check the integrity manifest first. Checksums detect changed bytes and carry no authorship guarantee.

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c verification/replay.sha256
sha256sum --quiet -c verification/prior.sha256
diff -u verification/imports <(sed -n 's/^replaying //p' verification/replay.log)
diff -u verification/key.order <(sed -n 's/^replaying //p' verification/key.log)
diff -u <(sort verification/imports) <(cat verification/batches/*.order | sort)
diff -u <(sort verification/imports) <(sort -u verification/imports)
for name in smooth mixed criteria graphs joint; do
  diff -u "verification/batches/r7-$name.order" \
    <(sed -n 's/^replaying //p' "verification/current/$name.log")
done
wc -l verification/names verification/imports verification/replay.log
```

For a fresh archive only, initialize a local index in the extracted directory. The helper reads local module paths from the Git index. No commit or remote is needed. If working in an existing repository, use a separate extracted directory for this procedure.

```bash
git init -q
git add -- TetraStereo
modules=()
while read -r name; do
  modules+=(--module "TetraStereo.Engine.RingRotor$name")
done < verification/names
python3 -B tools/build_lean_project_bounded.py --check "${modules[@]}" > extracted.plan
head -n 2 extracted.plan
awk '/^  TetraStereo\./{print $1}' extracted.plan > extracted.order
diff -u verification/order extracted.order
diff -u <(sort verification/imports) <(sort extracted.order)
```

Use the bounded build instructions below for this extracted project. The helper and its local imports are included.

## Optional bounded reproduction

Use the pinned Lean toolchain and matching Mathlib dependencies. Provision those dependencies and their caches in advance under the same aggregate protection. The following illustrates the Linux cgroup-v2 setup used for this project. Keep the same Bash session as the successful preflight above. Verify the selected set before building. If the process-tree limit is unavailable, stop after static inspection. A per-process limit, a job count or a timeout alone is insufficient.

```bash
refocusing_scope() {
  systemd-run --user --scope --expand-environment=no \
    --property=MemoryMax=6G --property=MemorySwapMax=0 bash -ec '
      group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
      test "$(cat "$group/memory.max")" = 6442450944
      test "$(cat "$group/memory.swap.max")" = 0
      exec "$@"
    ' _ "$@"
}
test "${#modules[@]}" = 1218
refocusing_scope python3 -B tools/build_lean_project_bounded.py "${modules[@]}"
```

After successful compilation this serial variant rechecks every local module. The path supplied to the checker includes the local and package Lean libraries.

```bash
refocusing_scope bash -ec '
  export LEAN_NUM_THREADS=1
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
  for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
  done
  while read -r module; do
    leanchecker -v "$module" </dev/null
  done < extracted.order
' > fresh-replay.log 2>&1
diff -u extracted.order <(sed -n 's/^replaying //p' fresh-replay.log)
```
