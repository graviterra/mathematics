# What the observations determine

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

This note accompanies the two second-revision manuscripts. The numerical examples use synthetic inputs. The results establish properties of mathematical observation laws, and do not validate molecular force fields or the accuracy of a particular simulation.

## What a position record can reveal

**A missing initial position.** For a free Langevin particle, knowing the starting position makes a single equal-split numerical position more informative about velocity than the full delayed exact phase trajectory. With both launch coordinates unknown these two experiments, even given the whole equal-split numerical record, are incomparable. In the more general split, the numerical experiment dominates the exact future precisely at the matching first shear and with divergent tail exposure. The proof constructs the exact integral-equation solution from the supplied Brownian process, proves its transition law and constructs the independent continuation at deterministic time. The delayed trajectory includes the state at the cut. The proof uses coordinate observations of a continuous path. See `Missing.OU.known_strict`, `incomparable`, `classification` and `power_tail` in `SplitMissing`.

**Lost positions.** To simulate the null sets after erasing a finite set of frames, replace a finite position prefix by independent normal vectors. Filling the holes with zero changes the initial midpoint by a sum of differences from the force maps evaluated at zero. That constant needs to be restored to read the residue in Theorem A.3. The projected residue law gives exactly the absolute continuity and singularity relations of the reported laws. Discarding a single frame whose map is bi-Lipschitz onto erases all infinite-record distinctions in measure class. The harmonic resonance gives the opposite conclusion. See `Split.Storage.erasures`, `errors`, `one_frame`, `subset`, `baoab` and `resonance`. Comparisons of null sets allow different probabilities for the same event.

**Finite weighted width.** `Budget.decode` works on the same bath event for every launch and every allowed report. A causal sensor uses only a finite true prefix and the common auxiliary randomness to produce a report prefix. For distinct midpoints, assumed absolute continuity would improve a uniform upper bound for a signed coordinate of the prefix correction by a fixed amount. Repetition contradicts boundedness. For admissible cells, a nonzero interior difference absorbs a sufficiently small tail. Thus a report shared by both full-measure images forces membership in the union of finite difference sums. Lusin separation converts disjoint images into a Borel separator. The exact hypotheses in `StorageBudget`, `StorageSensor`, `StorageIncomp` and `StorageEquiv` matter. The converse overlap and divergent-width argument in Theorem A.1 still require work.

**Matrix drifts.** The new matrix proof works with arbitrary known Borel kicks and invertible second drift and noise matrices in a finite-dimensional Euclidean space. The triangular observation map has a measurable inverse. In the recovered bath the displacement of row $i$ is an inner product with a known signed vector $t_i$. Adding a unit penalty to the finite information form gives a resolvent $C_F$ for each finite set of rows. If $F$ is contained in $G$, the squared norm of $(C_G-C_F)v$ is bounded by the drop of the scalar quadratic form. The limit exists for arbitrary increasing exhaustion, even with singular or noncommuting drift matrices. The range of the limit consists exactly of finite-energy shifts. Orthogonal directions therefore have estimated noise variance tending to zero. Subsequences for an orthonormal basis give one Borel decoder valid simultaneously for all launches. The proof only needs this subsequence conclusion. See `Ridge.range_iff`, `Ridge.project` and `MatrixLaunch.Model`.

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

In the Brownian limit, one independent normal sequence labels the intervals between switches. Adjacent intervals share a normal at the block boundary. Knowing the initial sign and the changes determines the sign word bijectively, so the changes are independent fair bits. `Spectral.Arc.thinning` proves the joint product of the retained and discarded Poisson masses on every finite range partition, conditional on the original history at its first positive range. `offset_cdf` and `offset_density` give the conditional displacement of a retained crossing. Adjacent offsets need not be independent. These two results concern the limiting labels. Their derivation does not establish convergence of the molecular crossing process.

## What a drift reveals

The sign decision uses a single curve event for all positive magnitudes. `Wiener.Process.drift_sign` derives the optimal test on an actual drifted Brownian history, and `drift_sign_transfer` transfers its error to the molecular bit under weak clock convergence and a long horizon.

For positive drifts, stopped likelihoods give equivalence of the entire upper-curve laws. Comparing drift $x$ with $2x$ bounds the terminal deficit and last switch. This yields the final affine leg and the exact infinite product in `Process.curve_likelihood`. There is a converse. From the likelihoods $L_x,L_{2x}$ relative to a positive base drift, the quotient $2 L_x/L_{2x}$ equals
$$
 e^{xS}\prod_j \cosh(xR_j).
$$
The samples at $x=1/(n+1)$ determine an entire function. The closest positive imaginary zero has height $\pi/(2R_1)$. Removing this factor and repeating recovers the ordered turns. A Borel embedding theorem supplies a measurable decoder. `Process.sufficiency_iff` gives both implications for likelihood factorization. Each drift may have its own exceptional null set.

The first ultimate minimum time is a retrospective variable. `Process.minimum_law` gives its conditional distribution given the entire curve as the sum of independent exponential variables on a product space. The zero-index dummy term contributes zero. `minimum_joint` gives the joint Laplace transform with the shortfall. `pair_density` and `pair_fisher` establish information $3/(2x^2)$ for the curve together with that time. `offset_fisher` gives $1/x^2$ for the terminal shortfall. The separate integral evaluations in `SplitFisher` and `SplitZeta` do not alone establish the entire curve's Fisher information.

## Verification

This package contains 485 local Lean 4.28.0 modules. Of these, 318 are unchanged from the preceding response package. The outer audit covers 484 imports and 4,904 theorem entries. The count includes private and generated declarations. The audit rejects local axioms and any theorem dependency beyond `propext`, `Quot.sound` and `Classical.choice`. The final module is itself included in the separate kernel replay.

The earlier README is retained as `previous.md` for the 318-module archive. Verification files whose names start with `current` document the present release. The proof archive includes the exact source, selected build plan, audit log, replay lists, output and source digests. Checks used an existing dependency cache. They are local Lean checks. The two permanent Palomar records below concern specific standalone Lean 4.37.1 proofs only.

- [Poisson switching](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) covers the conditional count from a Brownian process.
- [Prediction from switches](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) covers the three centered forecasts and variance reductions.

[Maintained audit source](https://github.com/graviterra/stereolib/blob/f6a54da6ef7bab9ec7d5de13d5feb521e5344d13/TetraStereo/Engine/RingRotorSplitEvidenceAudit.lean) · [Coverage of all numbered results](https://github.com/graviterra/mathematics/blob/main/preprints/split-langevin/2026-12-22/revision-2/claims.md)

### Reproduction

Read `BUILDING.md` for the workstation safety rules before building. Its full-repository examples assume a larger checkout. Extract the ZIP in a new, standalone directory. The helper selects tracked files, so initialize a local Git index there first. Use the pinned toolchain and Mathlib cache. The following Linux commands require user systemd scopes and cgroup v2. They check the exact import selection before starting a bounded build. If a process-tree limit cannot be established, stop before building.

~~~sh
set -euo pipefail
sha256sum -c --quiet SHA256SUMS
git init -q
git add -f -- TetraStereo
module=TetraStereo.Engine.RingRotorSplitEvidenceAudit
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
