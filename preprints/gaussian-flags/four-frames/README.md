# Seven readings and the information a sum must hide

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

Suppose three independent scores add to a total. Change which three questions you ask about the same three bits. Can the total stay the same under all 28 choices? The [29 independent loops](../one-octagon/) test whether the readings fit together. Even when they fit, the totals can differ.

**A sum must leave genuine uncertainty.** Suppose the worst mean squared error tends to zero in finite rational models and a single score converges in distribution to an atomless law. Pick two independent scores from that law and reveal their exact sum. In at least **one quarter** of observations the actual first score lies in the atomless part of its conditional distribution. A list of possible answers with positive probabilities, even a countably infinite list, cannot account for those observations.

[**Why the third reading matters**](MATCHING.md) · [**How the error depends on the number of scores**](SHIFT12.md) · [**Four tests with sharp error 1/2**](FOUR.md) · [Download the replay archive](https://github.com/graviterra/mathematics/raw/main/preprints/gaussian-flags/four-frames/reproduction.zip)

## What the bounds say

Use [the signed frame model](../one-octagon/ONE.md#the-finite-search). A reading is a nested family of rational subspaces. Scores are attached to basis positions displaying these subspaces. Within each binary basis and its dual a common splitting gives independent scores $a,b,c$ and their negatives. Compare two totals of the same polarity in a splitting of those two flags. Let $D$ bound their mean squared differences, on both signs. For the information bounds it suffices to bound the elementary changes of frame. The stronger requirement of exact independence for all disjoint matrix constructions is allowed throughout.

| Question | Answer and proof |
|---|---|
| Can a fixed number of levels suffice? | With variance $v$, $K$ levels and Shannon entropy $H$ in bits, [the weighted comparison](SHIFT12.md) gives $D\ge c_0 v e^{-8H}\ge c_0 v K^{-12}$ for an absolute $c_0>0$. Here $c_0=\exp(-2^{45})$ is explicit and extremely small. No optimal exponent is claimed. [Two shifted grids](SHIFT.md) give a second proof with exponent 14 and a conditional information dimension bound. [Three cells](ENTROPY.md) give explicit constants with a much larger exponent. |
| Can rare scores carry the variance? | [Uniform integrability](CONDITIONAL.md) preserves the unit variance in weak limits. [A fixed-width comparison](EXP.md) forces a finite exponential moment. The [tilt](TILTS.md) and [Fourier](FOURIER.md) tests apply after reweighting the limiting law. |
| Can a limiting score have exact point masses? | At most one. For a nonconstant limit it must be interior and have probability [below 37.6968%](ATOM.md). We do not know if even one is possible. |
| Can we improve the rational example by weighting individual directions? | [Four fixed comparisons](FOUR.md) give the sharp lower bound $1/2$ for the specified full exterior models. [Correlated sectors](SECTORS.md) retain the bound under the common scoring or signed torus hypotheses, including [unequal support sizes](TRIM.md) in the signed case. [Four swaps](SWAPS.md) give a second proof of the exchange step. |

The [13-dimensional support example](../four-directions/) has worst error $1/2$ with exact matrix independence. These arguments leave the Gaussian law possible. **Whether unrestricted finite-dimensional rational models with exact matrix independence can approach zero remains open.** The [construction using finite rings](../seven-closure/) reaches zero in a different limit.

## What Lean checked

The new results are written proofs with the following kernel-checked components. The geometric reductions, probabilistic conditioning, analytic estimates across scales and limiting arguments are outside these Lean statements.

| Module | Checked content |
|---|---|
| [FrameCover](lean/TetraStereo/Combinatorics/FrameCover.lean) | Four quotient maps are jointly injective under the listed separations. Any prescribed independent list partitions into independent images. |
| [OddExchange](lean/TetraStereo/Combinatorics/OddExchange.lean) | Private exchange inequality, four-swap budget and the $1/2$ and $2/7$ bounds from the edge and row hypotheses. |
| [GridGrowth](lean/TetraStereo/Combinatorics/GridGrowth.lean) | Restricted fixed-space dimension, variance estimate from the integrated three-cell bound, and finite entropy accumulation from per-grid estimates. |
| [PairMatching](lean/TetraStereo/Combinatorics/PairMatching.lean) | Matrix rank after deleting unmatched positions, scalar nearest-choice identity and discriminant bound under the probability inequality. |
| [TailBarrier](lean/TetraStereo/Combinatorics/TailBarrier.lean) | Exclusion of a first crossing for finite truncated exponential moments given the integrated inequality. |
| [ShiftCost](lean/TetraStereo/Combinatorics/ShiftCost.lean) | One-way rectangle rank, lower bound on the natural logarithm of two, and exponent conversions given the integrated estimates. |

## Reproduce

Use a [prepared Stereolib checkout](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544) with Lean 4.28.0, matching cached packages, user systemd scopes and cgroup v2. Inspect the plans before replaying. The script checks the bounded helper and runs one module at a time under an aggregate 4 GiB cap with swap disabled.

~~~sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~

[Kernel log](evidence/lean.log) · [Fresh extraction log](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/four-frames/fresh-replay.log) · [Earlier matrices and finite checks](../four-directions/)
