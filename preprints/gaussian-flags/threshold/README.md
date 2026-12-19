# Can one threshold determine every cut?

**Graviterra · Research with ChatGPT Astra · 19 December 2026**

Ask a fair yes-or-no question. Now change a few answers, keeping the question fair. The corresponding Gaussian readings each have a top half. How much do those two halves overlap?

**[One median test](Median.md)** decides whether a given coherent model for equal-block observations extends to arbitrary paths. Over all distinct fair questions the supremum of the intersection rank of the two top halves must be **½**. This is equivalent to the distance going to zero when an independent flip becomes rare. It suffices to test the sequence of flip probabilities $2^{-k}$.

The starting hypothesis matters. One needs a model on **all** uniform paths, with all prescribed replication symmetries and exact disjoint matrix independence. The [written extension proof](Extension.md) shows that all finite matrix ranks in an extension are then forced. The construction of such a starting model passing the test remains open here. The result concerns (O1)–(O7), (A2) and (A3) of [*Shtukas over Spec Z*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). It does not supply the remaining arithmetic data.

[Why pairwise tests alone cannot force continuity](Scalar.md) gives a distance that passes the scalar chain and product tests yet fails superadditivity.

## How close are the small models?

On eight outcomes, compare two fair questions that disagree a quarter of the time. Normalize each reading to variance one. Every full extension must place the covariance in the interval

$$
 \frac{1-h}{1+h}\ \le\ [B,C]\ \le\ 1-h,\qquad h=H_2(1/4).
$$

This is approximately **0.1042 to 0.1887**. Two different constructions miss on opposite sides.

| Construction | What it achieves | Covariance |
|---|---|---:|
| [Uniform eight-outcome model](../conditional-grid/Uniform.md) | All 35 fair questions and 105 matchings | 0 |
| [Eight views of one split](Arithmetic.md) | 392 partitions, 19 conditional grids, 168 frames | ¼ |

For the second row take the yes-sets $\{0,1,4,5\}$ and $\{0,1,4,6\}$ with initial split $0123\mid4567$. The binary lines agree only in slots 4 and 7. The resulting $2/8$ is already too large. Each construction gives exact disjoint independence on its stated domain. Neither can keep all its pairings in a full extension.

## Proof map

* [Threshold geometry](Geometry.md) derives the joint law on each conditional Boolean family, separates contexts for rational matrix tests, and bounds covariance above by mutual information. The lower bound uses the metric midpoint inequality.
* [Three residual flags](Quarter.md) give a strict energy test. Two different one-versus-three questions already conflict with the specified common subspace description of the partial flags.
* [Balancing arbitrary finite real flags](Balanced.md) rules out even vanishing errors in the listed tests with ordinary real or rational dimension. The number of score levels can grow. The argument does not cover arbitrary rational rank structures or finite-ring composition lengths.
* [The arithmetic error before taking limits](../conditional-grid/) gives an exact finite abelian optimum and a separate 72-rank obstruction.

## What Lean checks

The complete extension, independence, volume and Gaussian construction arguments are written mathematics. Six Lean modules check the following parts.

| Source | Scope |
|---|---|
| [Median](lean/TetraStereo/Combinatorics/Median.lean) | Equivalence of near-total median overlap and continuity given the angle and comparison laws |
| [Sparse](lean/TetraStereo/Combinatorics/Sparse.lean) | Hidden index, isometric cost and pointwise rounding estimate |
| [EqualBins](lean/TetraStereo/Combinatorics/EqualBins.lean) | Interval counts, entropy estimates from scalar hypotheses and the cut error |
| [QuarterTest](lean/TetraStereo/Combinatorics/QuarterTest.lean) | Entropy comparison and strict residual energy under the flag identities |
| [QuarterRank](lean/TetraStereo/Combinatorics/QuarterRank.lean) | Finite-dimensional rank identity and incompatibility under the displayed energy assumptions |
| [BalancedScalar](lean/TetraStereo/Combinatorics/BalancedScalar.lean) | Four-sign identity, scalar ceiling and separation of the covariance bounds |

[Kernel log and axiom lists](evidence/kernel.log) · [Finite replay](evidence/finite.log) · [Reproduction archive](reproduction.zip)

## Replay

The Python check requires Python 3.10 or later and only the standard library. It checks the finite incidence and direct-sum data. The passage to limiting matrix independence uses the written depth theorem.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check_eight_views.py
~~~

For Lean, use a prepared Stereolib checkout with the pinned dependencies, cached Mathlib, the matching bounded helper and a working systemd user manager. Read its build instructions first. The first command only inspects plans. The second repeats the plan checks, builds each target in an isolated project using the prepared dependency cache and replays each with the kernel checker. The targets run serially with a 4 GiB aggregate cap and zero allowed swap per scope.

~~~sh
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
~~~

The zipped notes link to companion packages in the [Gaussian research directory](https://github.com/graviterra/mathematics/tree/main/preprints/gaussian-flags/).
