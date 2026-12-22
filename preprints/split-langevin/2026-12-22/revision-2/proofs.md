# Joint molecular response and the cost of stopping

**Michael J Reale and ChatGPT Astra** · 22 December 2026

This proof extension accompanies [A statistical phase transition in split Langevin molecular dynamics](https://github.com/graviterra/mathematics/blob/7350287a38252095fc45058f96699f5226496e8c/preprints/split-langevin/2026-12-22/launch-transition.pdf) and [Brownian switching in split Langevin dynamics](https://github.com/graviterra/mathematics/blob/7350287a38252095fc45058f96699f5226496e8c/preprints/split-langevin/2026-12-22/brownian-switching.pdf). The original [coverage table](https://github.com/graviterra/mathematics/blob/7350287a38252095fc45058f96699f5226496e8c/preprints/split-langevin/2026-12-22/claims.md) records the earlier 243-module snapshot. This note updates the results below. It leaves the original PDFs and proof packages intact.

## What a small change in noise reveals

**Launch Theorem 3.4.** [Process.response_law](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseProcess.lean) proves joint weak convergence of the height curve, its marginal response and the readings at any countable list of fixed positive scales. In particular, halving the noise amplitude on a single random schedule has limiting information gain one or four, with equal weights. This distribution is over revealed clocks.

Let $J_N(s)$ denote the normalized precision at displacement amplitude $e^{-s}$, with the same schedule and horizon at every reading. Put $F_N(s)=\log J_N(s)/2$, $H_L(c)=F_N(cL)/L$ and $D_N=F_N'$. For $0<b\le d$ the proof uses the product space

$$
C([b,d])\times L^1((b,d])\times (\mathbb{R}^3)^\mathcal{I}.
$$

The first two coordinates are $H_L$ and $D_N(L\,\cdot)$. Probe $i$ records height, marginal and $J_N(c_i L+\log k_i)/J_N(c_i L)$ at prescribed $c_i,k_i>0$. The limiting curve $A(c)$ is the maximum of the Brownian path at the first attainment of range $c$. Write $I(c)$ for the indicator of an upper finish. The limiting triple is $(A(c_i), I(c_i), 1+(k_i^2-1)I(c_i))$. The gain formula also covers $k_i=1$. Different positive probe levels can lie outside the chosen compact interval.

The input is weak convergence of the interpolated cumulative log ratios on compact time intervals to the Brownian law specified by [Wiener.Process](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitWienerProcess.lean). The clock and the Brownian process may live on different probability spaces. The proof takes measurable increments, nonnegative damping, $v>0$, $L>0$ tending to infinity, and an interpolation agreeing with the walk divided by $L$ at every node $iv/L^2$. Paths use continuous real-line extensions. Only nonnegative times enter the calculation. [Long](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseLimit.lean) requires every bounded rescaled window to be available eventually. This holds for $N/L^2\to\infty$ and for infinite records. All horizons in the statement are nonempty.

### Why the derivative survives the limit

Uniform approximation by differentiable curves alone need not control their derivatives. Here each approximating slope lies between zero and one. Wherever the limiting slope is constant at either endpoint, the slope error has a fixed sign. The integral of its absolute value is the absolute change in height error across that interval. Cutting at the finitely many turns gives the [deterministic estimate](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseTransfer.lean)

$$
\int_b^d |D_N(Lc)-I(c)|\,dc
\le 2(1+\#\mathrm{turns}[b,d))\,\|H_L-A\|_{\infty,[b,d]} .
$$

[One sampled prefix](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseSandwich.lean) controls the log information regardless of how the record continues. [Grid approximation](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseSampling.lean) then gives the height limit. Neither this estimate nor the integrated slope limit needs continuity of the inverse range clock.

For each prescribed level, [the mean hitting-time formula excludes a right delay almost surely](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseDelay.lean). Two nearby range levels straddle that scale. Between them [the sum belonging to the inactive endpoint stays stable in relative error](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseStable.lean), while the product of the two normalized sums passes from small to large. This yields [the fixed-factor gain](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseGain.lean) and [the actual log derivative](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseCoupled.lean), even with an infinite continuation. The mark in the proof is incoming. Incoming and outgoing versions agree in the integral and at any prescribed countable list almost surely. They can differ at a path-selected switch.

[The mapping argument](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseMapping.lean) passes from weak convergence of clocks to weak convergence of observations without constructing a common almost-sure coupling. For a closed test, take closures of the input paths that pass at some index beyond each cutoff. These sets decrease. At a path in their intersection one can extract a convergent sequence of test-passing inputs. [Sequential transfer](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseSequence.lean) then gives the desired closed-set bound. [Measurability](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseBundle.lean) uses countably many height evaluations and distances to a dense family in L¹. [The representatives](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponsePaths.lean) give a continuous height and an integrable slope almost surely.

A separate [coupled proof](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseJoint.lean) gives almost-sure convergence. [Thresholded gains](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseLawGains.lean) at $c$ and $2c$ disagree with limiting probability $3/8$ when halving the amplitude and using threshold two. This statement concerns which side of the threshold a reading occupies. It makes no claim that two finite gains are exactly equal.

## When an online rule has seen enough

**Brownian Theorem 3.1 and Corollary 3.2.** [Depth.costs_iid](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitDepthNewIID.lean) handles bounded, centered iid log increments of variance $v>0$, adapted after each step. The next increment must be independent of every real observation measurable before the step. This allows auxiliary randomness subject to that condition. Take the symmetric displacement calibration, $0\le a<1$ and target fraction $0<\beta<1$. A bar reverses the signs of the log increments. Write $T$ for the first online certificate and $H$ for the shortest successful prefix in hindsight.

| Quantity | Limit in Lean |
|---|---|
| $v\,\mathbb E T/L^2$ | $1/2$ |
| $v\,\mathbb E\max(T,\bar T)/L^2$ | $1/2$ |
| $v\,\mathbb E\max(H,\bar H)/L^2$ | $1/2$ |
| $v\,\mathbb E\lvert T-\max(H,\bar H)\rvert/L^2$ | $0$ |

Waiting until **both opposed certificates** succeed costs the same to leading order as waiting for one. The proof works directly on the discrete schedule. For any natural-valued stopping rule $V$ with failure probability tending to zero, even $v\,\mathbb E\min(V,\lceil L^3\rceil)/L^2$ has lower limit at least $1/2$. The truncated statement also applies when the expectation of $V$ is infinite. A rule that can return an infinite stopping time lies outside this Lean type.

The key estimate tracks the sum of the squared distances from the current walk to its running maximum and minimum. The loss when a step extends the range is bounded by the increment bound times that extension. [The stopped estimate](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitDepthNewBill.lean), [failure comparison](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitDepthNewMiss.lean) and [paired bounds](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitDepthNewOpposite.lean) avoid a diffusion approximation.

The [retrospective mean of 1/3](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitDepthNewBrownian.lean) and [earlier mean of 1/6](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitDepthNewEarlier.lean) follow **conditional on the respective joint weak stopping limits**. The argument uses the online mean to control the sum of two nonnegative costs, without assuming uniform integrability separately. The stopping limits remain open in Lean. In particular the unconditional 50% premium for the molecular schedule still needs that step.

## Which switches are genuine

**Brownian Lemma 4.1 and Theorem 4.2.** [The identity between the two recursions](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitResponseIdentity.lean) holds for positive damping and finite or infinite horizons with constant displacement variance. It identifies their log derivatives before passing to any limit. For positive damping and nonempty records the [speed and width bounds](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitProfileNewSpeed.lean) include $|D'|\le 2D(1-D)$. The [analytic classification](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitProfileNew.lean) of arbitrary positive coefficient pairs has exactly one family with slope identically one half. It starts with $(a,a)$ for $a>0$ and continues with $(1,1)$ forever. The precision at variance $e$ is then $2a^2/\sqrt e$. This rules out that exception under the manuscript's common damping below one and explains the boundary at one.

[Three successive blocks](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitProfileNewBlockClock.lean) give quantitative relative errors for the rising and falling models using only sums over the clock. [The cover theorem](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitProfileNewBlockCover.lean) certifies all half roots, their signs, locations and log-gain errors when the prescribed disjoint transition patches and complementary quiet patches pass the tests. For a root $r$ the log-gain bound requires $k>0$ and $r+\log k$ in the patch interval extended by two on the right. [The partition theorem](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitProfileNewBlockPartition.lean) bounds the errors in both integrated counts, using $2D(1-D)$ and $|D'|$, against the actual number of half roots. It requires a nonempty certified partition.

The joint response law controls macroscopic slopes. It does not bound the number of short excursions near one half. A proof of the stochastic cover with vanishing errors, and hence of the marked crossing process limit, is still needed.

## Testing two launches and recovering a population

**Launch Theorem 1.1 and its consequences.** For a regular exact schedule in finitely many coordinates, measurable coupled position kicks are allowed. The [finite position law](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitLaunchNewFinite.lean) gives attained equal-prior and minimax error $\Phi(-\Delta_N/2)$ for arbitrary launches, including zero separation. Here $\Delta_N$ is the Euclidean distance between the means in whitened innovation coordinates. The [full-record Bayes error](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitLaunchNewInfinite.lean) is the decreasing limit of these errors. A [measurable involution](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitLaunchNewSwap.lean) reconstructs the innovations under one launch, negates them and simulates from the other. It exchanges the two laws even when singular, yielding an equal-error minimax rule.

[The first two saved positions](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitLaunchNewPopulation.lean) identify the population distribution of an independent launch from their **joint law**, assuming nonzero first damping and first tail coefficient in every coordinate. This places no moment or density restriction on that population. It gives neither exact estimation from a single trajectory nor a stability bound.

## Scope of this extension

Other open claims in the earlier table include unknown-position comparisons, storage and erasure results, the general matrix and non-Gaussian appendices, the velocity crossing and thinning argument, and the full drift, information and resolution results. The [separate infinite-clock proof](https://github.com/graviterra/mathematics/blob/3b23999ac42967d6eabb6de38953480430c5f9a9/Solution.lean) addresses termination on realizable histories for Brownian Theorem 5.3. It remains a separate Lean 4.37.1 project. The five earlier Palomar submissions do not cover this extension.

## Verification

The [extended Lean audit](https://github.com/graviterra/stereolib/blob/2a788fa0de41afb8dfc9ecf7d02fcd3c87f77f3c/TetraStereo/Engine/RingRotorSplitExtensionAudit.lean) imports 317 local modules. The full source set has 318 files including the audit. Its dependency check counted 3,575 theorem entries, including private and generated declarations. Only `propext`, `Quot.sound` and `Classical.choice` occurred. These counts refer to declarations, not distinct mathematical results.

Two isolated projects checked identical plans and final source hashes under Lean 4.28.0. Both used the pinned dependencies and cached artifacts for the original 243 modules. The second project compiled all 75 additions afresh. Four profile files then lost one trailing blank line each. Both projects reran their selected builds on the final sources. The two affected replay groups ran again. The standalone Lean checker replayed all 318 modules from their imports across six groups. This checks compiled proofs with Lean's kernel. The original dependencies were not rebuilt from scratch, and this is not an independent expert review or a Palomar registration.

The source archive includes project pins, the bounded helper, licenses, checked plans, replay lists, hashes and logs. `verification/initial.sha256` and `extension-build.log` record the pre-trim stage. `verification/sources.sha256` records the exact released files. In the extracted archive, verify the records with Bash.

~~~bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c verification/sources.sha256
cd verification
export LC_ALL=C
diff -u combined.plan repeat.plan
grep -F 'Checked 3575 theorem entries in 317 local modules' combined.log repeat.log
test "$(sort -u all.imports | wc -l)" -eq 318
for group in base cost profiles2 switches forecasts extension2; do
  diff -u "$group.imports" <(sed -n 's/^replaying //p' "$group.log")
done
diff -u <(sort all.imports) <(cat {base,cost,profiles2,switches,forecasts,extension2}.imports | sort)
diff -u <(sort sources.sha256) <(cat {base,cost,profiles2,switches,forecasts,extension2}.sha256 | sort)
cd ..
~~~

To repeat the focused check, first read `BUILDING.md`. Work only in a fresh extraction with the pinned toolchain and dependencies provisioned. The helper reads the Git index. Stop before building if an aggregate memory limit cannot be enforced.

~~~bash
git init -q
git add -- TetraStereo
module=TetraStereo.Engine.RingRotorSplitExtensionAudit
helper=tools/build_lean_project_bounded.py
python3 -B "$helper" --check --project-root . --module "$module" > extracted.plan
diff -u verification/combined.plan extracted.plan

response_scope() {
  systemd-run --user --scope --expand-environment=no \
    --property=MemoryMax=6G --property=MemorySwapMax=0 bash -ec '
      group="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
      test "$(cat "$group/memory.max")" = 6442450944
      test "$(cat "$group/memory.swap.max")" = 0
      exec "$@"
    ' _ "$@"
}
response_scope python3 -B "$helper" --project-root . --module "$module"
response_scope bash -ec '
  export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD/.lake/build/lib/lean"
  for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
  done
  while read -r module; do
    leanchecker -v "$module" </dev/null
  done < verification/all.imports
' > fresh.log 2>&1
diff -u verification/all.imports <(sed -n 's/^replaying //p' fresh.log)
~~~

The original software is distributed under Apache 2.0 and original writing under CC BY 4.0. Third-party materials retain their respective terms.
