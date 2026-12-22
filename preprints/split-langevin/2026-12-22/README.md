# Split Langevin dynamics and Brownian switching

**Michael J Reale, Ph.D. and ChatGPT Astra** · Graviterra · 22 December 2026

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

The [maintained Stereolib sources](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Engine/RingRotorSplitSwitchAudit.lean) share the import paths of this [dated snapshot](lean/TetraStereo/Engine/). The [Lean audit](lean/TetraStereo/Engine/RingRotorSplitSwitchAudit.lean) covers 2,931 theorem entries in 242 local imports. The [kernel replay](verification.md) also covers the audit module, for 243 sources in total. The [coverage table](claims.md) identifies the written arguments, including the full molecular response limit and the stopping asymptotics. The [numerical tests](numerics/) use synthetic trajectories and schedules.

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

The main gap in the Lean formalization is the passage from a general functional central limit assumption on the revealed schedule to convergence of the full information and derivative processes, including localization of the half-response crossings. The two papers give the arguments in writing. The scalar exponent and two-scale laws have separate Lean proofs under the hypotheses in the table. Other remaining arguments are listed by result in [the coverage table](claims.md).

These preprints and their proof supplement are dated 22 December 2026. No external peer review, historical priority or empirical validation is claimed.

## Citation and reuse

Cite the named authors, individual title, 22 December 2026 edition and the theorem or page used. For reproducibility include the Git revision and the [reproduction archive digest](../../../verification/records/split-langevin.sha256). See [licenses by material](../../../CITATION.md#licenses-by-material) for the writing, figures and software.
