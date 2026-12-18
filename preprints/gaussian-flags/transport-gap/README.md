# Can averaging erase the error in seven readings?

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

Three fair coins give seven parity readings. Choose three readings that determine all the others. The score of the whole system should agree whichever such coordinates we use. To measure disagreement, compare the total scores in a basis that resolves both totals and average the squared differences. Include the dual coordinates as well. Call the largest such error $D$.

One way to approach a Gaussian is to add many independent small scores. **That can fix the shape of the distribution while leaving a permanent error in the totals.** In the signed rational model below, six specific comparisons already force a positive error when the number of levels *in each block* stays bounded. The block dimensions and the number of blocks can grow without limit.

[Proof and hypotheses](PROOF.md) · [Lean source](lean/TetraStereo/Combinatorics/FlagCost.lean) · [Kernel log](evidence/lean.log) · [Download the replay](https://github.com/graviterra/mathematics/raw/main/preprints/gaussian-flags/transport-gap/reproduction.zip)

## What the bounds say

The model uses finite-dimensional rational vector spaces with real scores. Each frame has a simultaneous splitting with opposite scores on the dual coordinates. Two specified readings have the same distribution and exact product ranks at matching thresholds. The [six comparisons](PROOF.md#six-comparisons) use both signs. The full independence requirements of the [Gaussian problem](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/nested-geometry/CRITERION.md) imply these particular rank requirements.

| Assumptions | Lower bound for the maximum mean squared error |
|---|---|
| A common score grid with spacing $h$ and an exactly independent half-mass cut | $h^2/40$ |
| One block, at most $K$ real levels across the signed coordinates, singleton variance $v$ | $v/(20K^2\,144^K)$ |
| Independent product slots, at most $K$ levels in each block, centered errors adding with weights $w_i$ and singleton variances $v_i$ | $\sum_i w_i^2 v_i/(120K^2\,144^K)$ |

For example, take independent blocks with fair scores $-1,+1$. Each block has a comparison with error at least **1/10**. The comparison can change from block to block. If the squared weights sum to one, one of the six comparisons still has error at least **1/60** in the product. This holds even when the largest weight tends to zero. If the blocks are identical with the same comparisons, the original **1/10** survives.

The distinction matters for a sum of $m$ fair signs divided by $\sqrt m$ with odd $m$. Its spacing alone gives $1/(10m)$. If its frame comparisons actually come from adding independent two-level blocks, the stronger constant bound applies. A score histogram alone cannot tell us which situation we are in.

## What could still work?

The [seven-reading limit](https://github.com/graviterra/mathematics/tree/main/preprints/gaussian-flags/seven-closure) starts with finite **rings**. Here each finite stage is a vector space over the rationals. The bounds show why replication of bounded-level rational blocks cannot replace the ring construction. The numerical constants are conservative. We have no zero-defect sequence of general finite rational stages and no theorem excluding every such sequence.

A successful product construction with unit total variance must put asymptotically all its variance in blocks whose numbers of levels escape every fixed bound. The [proof](PROOF.md#independent-products) gives the statement for mixtures of block sizes. Preserving exact independence for all matrix operations is a further requirement on candidates.

## Replay

Use a [prepared Stereolib checkout](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544) with matching Lean 4.28.0 and cached Mathlib. The script requires user systemd scopes and cgroup v2. Inspect both single-target plans first. Each isolated build and kernel replay runs serially with a 4 GiB aggregate memory limit and zero swap allowance.

~~~sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~

The [fresh extraction log](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/transport-gap/fresh-replay.log) accompanies the archive. See [licensing and attribution](https://github.com/graviterra/mathematics/blob/main/CITATION.md).
