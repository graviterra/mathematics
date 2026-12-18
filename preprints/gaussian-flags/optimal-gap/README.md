# Seven readings and a sharp two-level limit

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

Flip three coins. Instead of asking how the first landed, ask whether the first two landed differently. With the other two answers you can still recover the three flips. If each reading carries a score, how much can the total change under a change of questions?

In the [finite signed rational model](../nested-geometry/CRITERION.md), a score is a family of nested subspaces. A frame consists of three independent parity questions. Compare two totals on a common basis and average their squared difference. Write **D** for the worst such cost over all frame pairs on either side, including the dual readings. Each singleton has mean zero and variance one.

| Class | What we can prove |
|---|---|
| One common two-level law, bias allowed to vary | **The infimum of D is exactly ½**, with exact matrix independence. Four comparisons force the lower bound. A family of increasingly rare scores approaches it. |
| Normalized independent sums of these blocks | The same infimum holds, even along sequences with Gaussian marginal limits. |
| Arbitrary finite signed scores | The average over 84 elementary positive changes exceeds **0.0226214**. The [five-level example](../four-directions/FOUR.md) has D = ½. The unrestricted infimum remains open. |

[**Four comparisons force ½**](POLAR.md) · [**How rare scores approach ½**](RARE.md) · [**The bound for arbitrary scores**](TILT.md) · [**Download the replay**](https://github.com/graviterra/mathematics/raw/main/preprints/gaussian-flags/optimal-gap/reproduction.zip)

The two-level result is an infimum across models. We have no finite two-level equality example. The construction says nothing about sharpness at a prescribed bias such as a fair coin. Four directions with a high score whenever any direction is occupied behave differently from four independent binary readings whose scores are added.

## What changed in the proof

The general argument changes the Euclidean metric once for all 35 flags. It balances 21 pair totals alongside 14 singletons. The [previous translation](../arithmetic-depth/GAP.md#5-translation-to-lean) from rational flags to a bound on 84 frame comparisons is now implemented in Lean. The lower bound holds even when only the stated parts of the exact product laws are required.

The two-level proof uses a different fact. Around a square of projections three corners pair the two choices in the same order. The fourth reverses them. Subtracting and adding the commutation identities forces a rank loss somewhere on the square. That loss measures squared cost exactly for two levels. Applying the square separately at every threshold does not control all the cross terms in a general multilevel cost.

## Verification map

| Lean source | Kernel-checked statement |
|---|---|
| [RationalFlags](lean/TetraStereo/Combinatorics/RationalFlags.lean) · [Resolution](lean/TetraStereo/Combinatorics/Resolution.lean) | Scalar extension preserves intersection ranks and costs. The metric displays are constructed from fixed bases. |
| [SignedFrames](lean/TetraStereo/Combinatorics/SignedFrames.lean) · [SpectatorBins](lean/TetraStereo/Combinatorics/SpectatorBins.lean#L357) · [FrameGap](lean/TetraStereo/Combinatorics/FrameGap.lean) | Different frame bases give the same spectator subspaces. The spectator cancels and the elementary mean equals the line mean. |
| [ExactFrames](lean/TetraStereo/Combinatorics/ExactFrames.lean#L126) · [TiltBound](lean/TetraStereo/Combinatorics/TiltBound.lean#L113) | The previous 3/140 and strengthened 113107/5000000 bounds from rational frame data. |
| [PolarFrames](lean/TetraStereo/Combinatorics/PolarFrames.lean#L188) · [PolarAll](lean/TetraStereo/Combinatorics/PolarAll.lean#L54) | Four costs sum to at least two from fourteen cut subspaces. All 21 squares, the 42-cost mean and a divisibility test for equality. |
| [RareLaw](lean/TetraStereo/Combinatorics/RareLaw.lean) · [RareModel](lean/TetraStereo/Combinatorics/RareModel.lean#L74) · [RareBound](lean/TetraStereo/Combinatorics/RareBound.lean#L92) | Exact word counts and product laws. Given the degree decomposition and ranks, every cost is at most ½ + 351/m for m ≥ 14. This approaches ½. |

The [exterior realization and tensor proof of matrix independence](RARE.md#exact-matrix-independence) are written mathematics. Lean checks the two estimates at their stated interfaces. The exact infimum uses both the written and formal arguments. No claim of historical priority is made.

## Reproduce

Use a prepared [Stereolib](https://github.com/graviterra/stereolib) checkout with the matching Lean 4.28.0 toolchain, dependency manifest, cached Mathlib imports and bounded helper. The replay requires Linux with user systemd and memory cgroups. From this directory or a clean extraction run

```sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/Stereolib
bash lean/replay.sh /path/to/Stereolib --run
```

The first script call inspects the plans. The second checks the plans again, compiles just the named dependencies in a disposable project and replays each module through leanchecker. Each scope is limited to 4 GiB with swap disabled. The package contains **21 modules and 136 axiom reports**, including pinned copies of FanoGap and FourDirections. Cached reports can recur in the raw logs. The [development log](evidence/lean.log) combines focused runs. The [fresh replay log](fresh-replay.log) is kept alongside the archive to avoid a circular checksum.

[File hashes](SHA256SUMS) · [Archive hash](../../../verification/records/gaussian-flags.sha256) · [All Gaussian filtration notes](../)
