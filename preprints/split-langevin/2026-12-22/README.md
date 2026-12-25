# Split Langevin dynamics and Brownian switching

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

## Published manuscripts

Hexagon published version 2 of both papers on 23 December 2026.

| Manuscript | Hexagon | PDF | TeX and figures |
|---|---|---|---|
| A statistical phase transition in split Langevin molecular dynamics | [2612.06161v2](https://hexagonmath.org/2612.06161v2) | [45 pages](revision-2/launch-transition.pdf) | [ZIP](revision-2/launch-transition.zip) |
| Brownian switching in split Langevin dynamics | [2612.06164v2](https://hexagonmath.org/2612.06164v2) | [47 pages](revision-2/brownian-switching.pdf) | [ZIP](revision-2/brownian-switching.zip) |

[Revision guide](revision-2/) · [Five Palomar registrations](#standalone-lean-4371-proofs) · [Coverage of all 37 results](revision-2/claims.md) · [Lean archive and replay](revision-2/observation-lean.zip)

## First edition

The original papers are available on Hexagon as [2612.06161v1](https://hexagonmath.org/2612.06161v1) and [2612.06164v1](https://hexagonmath.org/2612.06164v1). The proof supplement is unchanged.

| Paper | Question | Source |
|---|---|---|
| [A statistical phase transition in split Langevin molecular dynamics](launch-transition.pdf) · 42 pages | Can positions alone reveal the launch velocity? | [TeX](source/launch-transition/launch-transition.tex) |
| [Brownian switching in split Langevin dynamics](brownian-switching.pdf) · 36 pages | When has a trajectory recorded enough information? | [TeX](source/brownian-switching/brownian-switching.tex) |
| [From Brownian turns to information profiles](switch-proofs.pdf) · 8 pages | How are the switches constructed and what can timing order change? | [TeX](source/switch-proofs.tex) |

[**Download the reproduction archive**](reproduction.zip) · [37 numbered results](claims.md) · [Verification](verification.md) · [Adversarial checks](review.md) · [Checksums](../../../verification/records/split-langevin.sha256)

## What does halving the noise buy?

With a known starting position, the idealized midpoint scheme can recover a launch velocity from an infinite record of exact positions. Adding independent Gaussian displacement noise destroys exact recovery. The question becomes how fast Fisher information grows as that noise shrinks.

At constant midpoint timing, halving a small noise amplitude asymptotically doubles the information. When the revealed log timing ratios satisfy the Brownian invariance principle in Theorem 3.4, the limiting gain on the same schedule is **one or four, each with probability one half**. The distribution is over schedules. The Brownian motion models accumulated timing variation. The thermal kicks are a separate source of randomness.

The companion studies the cost of deciding when to stop. Assume the symmetric calibration of Theorem 3.1 and bounded, independent, identically distributed log timing ratios with mean zero and positive variance, independent of both baths. To capture a fixed fraction strictly between zero and one, the optimal reliable online rule needs **50% more frames** in expectation to leading order than the shortest prefix chosen with hindsight. Reliability means success with probability tending to one.

## What has been checked?

The [revision 2 proof guide](revision-2/observations.md) describes the 1,237-module Lean archive. Its [coverage table](revision-2/claims.md) lists the declarations and assumptions for each numbered result. The [earlier 318-module guide](revision-2/proofs.md) covers the joint molecular response limit and the optimal online stopping cost.

The [first-edition Lean audit](lean/TetraStereo/Engine/RingRotorSplitSwitchAudit.lean) covers 2,931 theorem entries in 242 local imports. The [kernel replay](verification.md) also covers the audit module, for 243 sources in total. The original [coverage table](claims.md) describes this [dated snapshot](lean/TetraStereo/Engine/), which shares import paths with the [maintained Stereolib sources](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Engine/RingRotorSplitSwitchAudit.lean). The [numerical tests](numerics/) use synthetic trajectories and schedules.

The central Brownian construction and the centered curve prediction theorem now follow from the assumptions in [Wiener.Process](lean/TetraStereo/Engine/RingRotorSplitWienerProcess.lean). The clock supplies continuous paths adapted to a filtration, starts at zero and has independent centered Gaussian increments of the specified variances. These hypotheses describe the limiting random schedule. The independent Gaussian noise in the molecular integrator plays a different role.

## What one extra turn is worth

Stop when the range first reaches $C>0$. Write $R_0=C$ and list the turning ranges below it as $R_1>R_2>\cdots$. Put $I=1$ for an upper finish and zero otherwise. With the largest $n$ turns retained, the relevant statistic is
$$
Q_n=\sum_{i=1}^n R_i^2+R_n^2/2.
$$
Each row is a least-squares forecast given these turns and the terminal sign. Gains compare mean squared error to prediction by the unconditional mean.

| Target | Forecast | No turns | One turn | Full curve |
|---|---|---:|---:|---:|
| Completion | $(C^2+Q_n)/3$ | 0 | 4/15 | 1/3 |
| Earlier extremum | $Q_n/3$ | 0 | 4/7 | 5/7 |
| First time of the maximum | $(IC^2+Q_n)/3$ | 5/16 | 9/16 | 5/8 |

Each forecast incurs exactly $C^4/(36\cdot5^n)$ more squared risk than its full-curve version. In particular another retained turn removes four fifths of the **remaining excess risk**. The final traversal duration is independent of the entire upper curve together with the earlier extremum time, at each fixed positive terminal range. These observations require reaching completion. They do not certify an early stopping rule.

## How the proof fits together

1. [Range sampling and Poisson counts](lean/TetraStereo/Engine/RingRotorSplitSwitchBrownian.lean) and [turn enumeration](lean/TetraStereo/Engine/RingRotorSplitPoissonBrownian.lean) give the count law conditional on the original stopped past and the independent uniform successive ratios. Counts use the half-open interval from the lower level through levels strictly below the upper one.
2. [Two tilted martingales](lean/TetraStereo/Engine/RingRotorSplitSwitchKernel.lean) give a discounted transition with two scalar multipliers. [Finite sign events](lean/TetraStereo/Engine/RingRotorSplitSwitchPartition.lean), [mesh convergence](lean/TetraStereo/Engine/RingRotorSplitPoissonMeshLimit.lean) and [removing the cutoff](lean/TetraStereo/Engine/RingRotorSplitSwitchTransform.lean) yield the completion transform. The [Euler product](lean/TetraStereo/Engine/RingRotorSplitWienerProduct.lean) identifies the modes.
3. [Approximation below the last turn](lean/TetraStereo/Engine/RingRotorSplitWienerProductEvent.lean) supplies the earlier transform. [Joint transforms](lean/TetraStereo/Engine/RingRotorSplitWienerProductCurve.lean) and [independence](lean/TetraStereo/Engine/RingRotorSplitWienerProductIndep.lean) use additional weighted tests of the future. The [likelihood](lean/TetraStereo/Engine/RingRotorSplitSwitchTilt.lean) and [sign decision](lean/TetraStereo/Engine/RingRotorSplitPoissonBiasCurve.lean) concern fixed-range stopped exponential tilts.
4. The [full curve](lean/TetraStereo/Engine/RingRotorSplitSwitchForecast.lean) and [finite turn forecasts](lean/TetraStereo/Engine/RingRotorSplitExtremaRank.lean) are optimal against all square-integrable competitors on their respective observation fields. [Exact gains](lean/TetraStereo/Engine/RingRotorSplitSwitchRank.lean) include zero retained turns.

## Why order matters in molecular dynamics

[Eight steps](lean/TetraStereo/Engine/RingRotorSplitSwitchOrderWitness.lean) suffice. Two schedules have the same multiset of rows, the same multiset of visited cumulative products and the same two comparison sums. For the scalar forced position law, halving the displacement noise leads to limiting gains **5/2 and 8/5**. There are finite witnesses strictly on opposite sides of two. The schedules have different baseline information. Their ratios become unbounded in the limit. See page 17 of the main paper.

The revised proofs establish joint convergence of the information and marginal response under the stated clock invariance principle and horizon assumptions. They also construct a partition and locate every signed root under strict inequalities on the extrema of the limiting path. A direct argument gives the retrospective means without any weak limit. The joint stopping law uses a clock invariance principle. The [revision 2 coverage table](revision-2/claims.md) gives the hypotheses and Lean declarations for the almost-sure inequalities, the joint switch law and the fitted velocity crossings in Theorems 4.2 and 4.3 of the Brownian paper.

These preprints and their proof supplement are dated 22 December 2026. No external peer review, historical priority or empirical validation is claimed.

## Citation and reuse

Cite the named authors, individual title, Hexagon version and the theorem or page used. For reproducibility include the Git revision and the checksum for the files you used, either [revision 2](revision-2/SHA256SUMS) or the [first edition](../../../verification/records/split-langevin.sha256). See [licenses by material](../../../CITATION.md#licenses-by-material) for the writing, figures and software.

## Standalone Lean 4.37.1 proofs

Each linked project contains a statement built from Mathlib definitions, a separate proof, a comparison configuration and a verification report. The challenge file leaves the designated proof blank by design. Comparator matched each statement against its proved version, checked the permitted axioms and accepted the exported declarations under Lean, NanoDa and con-ron. Each row links to the local report, the public preflight and Palomar’s verification run. The final column identifies the registered statement. The [revision guide](revision-2/) groups these statements by manuscript.

| Result | Compared declaration | Scope | Public checks | Palomar registration |
|---|---|---|---|---|
| [Conditional Poisson switches](https://github.com/graviterra/mathematics/tree/00d0723ab15a377b2357638524ff7b3eb59f90b5) | [`BrownianRange.switching`](https://github.com/graviterra/mathematics/blob/00d0723ab15a377b2357638524ff7b3eb59f90b5/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/00d0723ab15a377b2357638524ff7b3eb59f90b5/verification/comparator.json) | For each positive starting range the law of the count conditional on the stopped past is Poisson. The chance of ending at the other extreme on doubling the range is 3/8. | [Preflight](https://github.com/graviterra/mathematics/actions/runs/51122491922) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51124369636) | [PALOMAR-2026-12-22-000174 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000174&version=1) |
| [Information at two noise levels](https://github.com/graviterra/mathematics/tree/29d6c51202619f6414bad2bdac0e2164173da6e3) | [`LangevinScale.two_scale`](https://github.com/graviterra/mathematics/blob/29d6c51202619f6414bad2bdac0e2164173da6e3/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/29d6c51202619f6414bad2bdac0e2164173da6e3/verification/comparator.json) | For bounded centered i.i.d. log ratios with positive variance, the two strict upper tails converge jointly to probabilities for one stopped Brownian path. Both full and growing finite records are covered. | [Preflight](https://github.com/graviterra/mathematics/actions/runs/51122537425) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51127453015) | [PALOMAR-2026-12-22-000199 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000199&version=1) |
| [Optimal retrospective forecasts](https://github.com/graviterra/mathematics/tree/d79fbc72ac0f1611d9c66e0c99edb3e7dc8a6282) | [`BrownianPrediction.forecasts`](https://github.com/graviterra/mathematics/blob/d79fbc72ac0f1611d9c66e0c99edb3e7dc8a6282/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/d79fbc72ac0f1611d9c66e0c99edb3e7dc8a6282/verification/comparator.json) | For zero drift and a fixed terminal range, the final side and ranked turns give the optimal estimates of three times. The finite-list theorem includes zero retained turns. | [Preflight](https://github.com/graviterra/mathematics/actions/runs/51122546227) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51130423804) | [PALOMAR-2026-12-22-000175 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000175&version=1) |
| [Exact launch classification](https://github.com/graviterra/mathematics/tree/3fd22331f52902af64f7ac276a0110830846a96f) | [`ExactLaunch.classification`](https://github.com/graviterra/mathematics/blob/3fd22331f52902af64f7ac276a0110830846a96f/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/3fd22331f52902af64f7ac276a0110830846a96f/verification/comparator.json) | One decoder recovers the visible coordinates simultaneously for all launches. Equivalence, singularity, measurable recovery and independent launch populations are covered. | [Preflight](https://github.com/graviterra/mathematics/actions/runs/51122556175) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51134041594) | [PALOMAR-2026-12-22-000198 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000198&version=1) |
| [Number of readings](https://github.com/graviterra/mathematics/tree/3b23999ac42967d6eabb6de38953480430c5f9a9) | [`InverseReadings.sharp_count`](https://github.com/graviterra/mathematics/blob/3b23999ac42967d6eabb6de38953480430c5f9a9/Solution.lean) · [Report](https://github.com/graviterra/mathematics/blob/3b23999ac42967d6eabb6de38953480430c5f9a9/verification/comparator.json) | For a known length N, every panel of 2N−1 distinct positive variances identifies the recoverable parameters. The finite adaptive lower bound uses well-founded strategies. For infinite clocks, the rule need only terminate on realizable records. | [Preflight](https://github.com/graviterra/mathematics/actions/runs/51145392873) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51147102803) | [PALOMAR-2026-12-23-000014 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000014&version=1) |

The [full Lean 4.37.1 port](https://github.com/graviterra/mathematics/tree/42e264c2a53ced8bc0c3845fba078e57368a44dd) preserves the paths of all 243 source modules. Standalone kernel replay covered every module. The audit of the 242 imports counted 3,004 theorem entries, including 693 hidden from public lookup. The difference from the 4.28.0 count includes compiler-generated declarations.

The five projects share 145 distinct source modules with this port. Only the five linked statements underwent these specific comparisons. The [revision 2 coverage table](revision-2/claims.md) records the scope and limitations of the Lean results across both papers.

## Why a finite experiment can miss an infinite tail

The [dated coverage table](claims.md) describes the original Lean 4.28.0 proofs. The [standalone proof of the infinite-clock result](https://github.com/graviterra/mathematics/blob/3b23999ac42967d6eabb6de38953480430c5f9a9/Solution.lean) goes further. A deterministic rule may choose each positive query variance from the previous answers. We assume that it stops for every infinite clock with the prescribed positive second coefficients. Its behavior on unrealizable histories is unrestricted.

Suppose the next query is $x$. Choose the next coefficient pair with $u=xv$. If the rest of the clock contributes $W$ at $x$, that step returns

$$
\frac{(u+v)^2+(u^2+xv^2)W}{1+x+xW}=(1+x)v^2.
$$

The tail has disappeared from this answer. Earlier choices already protect their own answers, so the first $n$ pairs fix the first $n$ rounds. The proof constructs one infinite clock with these prefixes **before** invoking termination. On that clock the rule stops after finitely many rounds. Every continuation of the stopping prefix gives the same stopped history, even if all later first coefficients change. This argument leaves the finite-length theorem's well-founded strategy hypothesis intact.
