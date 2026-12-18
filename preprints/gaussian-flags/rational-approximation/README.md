# A finite test for exact independence

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

Can finite-dimensional rational vector spaces approximate the seven Gaussian readings while preserving exact independence? A candidate has to pass tests involving rational matrices with **no bound on their size**. Lean proves that for a fixed arrangement in dimension $n$, one chain of at most $n$ nonzero subspaces controls those tests.

[The independence proof](INDEPENDENCE.md) · [Limits of rational approximations](LIMITS.md) · [Six Lean modules](lean/TetraStereo/Combinatorics/) · [Kernel log](evidence/lean.log)

## Why ordinary dimension checks can miss a dependence

Draw four lines through the origin in each of two planes. Both drawings use the horizontal, vertical and diagonal lines. Give the fourth line slope **2** in one drawing and **3** in the other. Pair corresponding lines to make four two-dimensional subspaces of a four-dimensional space. Take the first drawing as the independent block to test.

Every subspace made by taking sums and intersections has exactly half its dimensions in the first block. The two drawings even split along the same coordinate blocks. Now take a horizontal vector $x$ and a vertical vector $y$ and require

* $x+y$ to lie on the diagonal,
* $x+2y$ to lie on the fourth line.

The diagonal forces the two lengths in each copy to agree in signed coordinates. In the slope-2 drawing every length works. In the slope-3 drawing only zero works. The possible values of $x$ form **one line entirely in the first block**. Independence fails. Lean checks [every sum and intersection](lean/TetraStereo/Combinatorics/RationalWitness.lean#L107) and [the detecting relation](lean/TetraStereo/Combinatorics/RationalWitness.lean#L119).

## What replaces the unbounded tests?

Allow any linear map that sends each marked subspace into itself. A subspace is *stable* if every such map preserves it. Choose a maximal chain of stable subspaces from zero to the full space. The chain depends only on the markings.

| What must be checked | Exact conclusion |
|---|---|
| One outside cut $B$ | A projection onto $B$ preserving every marking and proportional intersection dimensions along the chain are necessary and sufficient for the [single-cut rank tests](lean/TetraStereo/Combinatorics/RationalSplit.lean#L615). |
| Several bins in a direct sum | Each bin projection must preserve every marking. Together with the same chain checks per bin this is [equivalent to the tests against every bin](lean/TetraStereo/Combinatorics/RationalSplit.lean#L1066). |
| Both blocks use matrices | Those conditions [give the exact box product](lean/TetraStereo/Combinatorics/RationalSplit.lean#L982) for all finite expressions when the outside inputs are sums of bins. |

The bound counts rank comparisons **per bin** once the chain is given. It excludes the work of finding that chain and checking the projections. The proof is existential.

## What remains open

The [seven-reading construction](https://github.com/graviterra/mathematics/tree/main/preprints/gaussian-flags/seven-closure) uses finite rings to obtain a rational limit. This package gives a finite independence criterion and rules out several routes to rational stages. It leaves open a sequence of finite rational spaces with exact independence, diffuse Gaussian score limits and vanishing discrepancy of the required sums. No priority claim is made.

## Replay

From the [reproduction archive](https://github.com/graviterra/mathematics/raw/main/preprints/gaussian-flags/rational-approximation/reproduction.zip), use a prepared [Stereolib checkout](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544) with the matching toolchain and cached Mathlib. The script verifies the bounded helper checksum and plans one target at a time. Inspect the plans before running. The replay requires user systemd scopes and cgroup v2. Each scope caps the whole process tree at 4 GiB with zero swap allowance.

~~~sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~

The archive contains the sources, proof notes, manifest and initial replay. The [fresh extraction log](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/rational-approximation/fresh-replay.log) accompanies it. The column argument adapts the corresponding section of [SevenModel](https://github.com/graviterra/mathematics/blob/2eb0fd96dc68be7154ade0d57d1211beb4d8f655/preprints/gaussian-flags/seven-closure/lean/TetraStereo/Combinatorics/SevenModel.lean#L3184) to ordinary finite dimension. See [licensing and attribution](https://github.com/graviterra/mathematics/blob/main/CITATION.md).
