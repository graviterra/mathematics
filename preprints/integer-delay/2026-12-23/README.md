# The exact integer delay under pairwise exclusions

**Michael J Reale, Ph.D. · Graviterra · 23 December 2026**

[Hexagon 2612.06621v1](https://hexagonmath.org/2612.06621v1) · [Published PDF](integer-delay.pdf) · [TeX upload](delay-hexagon.zip) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000173&version=1) · [Lean sources](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3) · [Proof ZIP](palomar-integer-delay.zip) · [Checksums](../../../verification/records/integer-delay.sha256)

## How long must the first winning word be?

Each probe assigns a real score to each row. Every score is at most 1, and at most one row gets a positive score. A word adds the scores of its probes, allowing repetitions. For every pair of distinct rows $i,j$, no word of length at most $q_{ij}+1$ may score positively on both. The weights are symmetric nonnegative integers with zero diagonal.

**Theorem 1 gives the exact minimum over all admissible finite probe tables.** Choose an order of the rows and compute

$$
a_i = 1 + \sum_{j\text{ earlier than }i} q_{ij}a_j.
$$

The least possible length of a word scoring positively on every row is the minimum of $\sum_i a_i$ over all orders. Each $a_i$ counts increasing paths ending at $i$, multiplying the edge weights along each path and counting the singleton once.

For example, with three rows and every weight equal to two, the counts are $1,3,9$. Thirteen probe occurrences suffice. Use each row’s probe that many times, scoring one on its own row, zero on earlier rows and minus two on later rows. Every total is one. The lower bound rules out twelve occurrences even when the alphabet and all the real scores can be chosen freely subject to the exclusions.

## Eight formal statements

[PALOMAR-2026-12-24-000173 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000173&version=1) · [Public record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-24-000173-v1.json) · [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51371943167) · [Preserved source](https://github.com/PalomarArchive/graviterra--mathematics--718fd175faf5/releases/tag/palomar%2FPALOMAR-2026-12-24-000173-v1%2F95ee6f9ea5f17c69b340275c7c0a0652d7a280b3)

Palomar registered all eight statements on 24 December 2026. The [mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-24-000173-v1/27dbe977b397a7aa4b6a743a6657279e9489a29027ccfe9556bfee864237bc73/mechanical-report.json) records the verification. The [automated editorial review](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-24-000173-v1/27dbe977b397a7aa4b6a743a6657279e9489a29027ccfe9556bfee864237bc73/review.json) reported no blocking issues, warnings or requested changes.

All names below belong to `Replication.GraphMargin`. The [comparison configuration](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/comparator-integer-delay.json) selects the [statements](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/Challenge.lean) checked against the [solution](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/Solution.lean) in Lean 4.37.1.

| Paper | Lean proof | Result |
|---|---|---|
| Theorem 1 | [`integerDelay_eq_pathMinimum`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/DelayEquality.lean#L2049) | Equality of minima, including the empty row family |
| Theorem 1 | [`unrestricted_delay`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/DelayEquality.lean#L2027) | An ordered table attains unit scores and competes against every finite alphabet |
| Theorem 1 | [`unrestricted_order_lower`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/DelayEquality.lean#L2019) | Lower bound for each winning word |
| Theorem 2 | [`demand_order`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/Demand.lean#L13) | Order bound with demands on active rows |
| Corollary 6 | [`unrestricted_priced_lower`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/DelayEquality.lean#L2022) | Bound with nonnegative integer prices and thresholds |
| Section 7 | [`constant_delay`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/Constant.lean#L76) | Common weight $h-1$ gives $1+h+\cdots+h^{n-1}$ for $n\geq1$ rows and $h\geq1$ |
| Section 7 | [`constant_delay_three`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/Constant.lean#L90) | Three rows with common weight two give 13 |
| Section 1 | [`empirical_delay`](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/TetraStereo/Replication/Empirical.lean#L103) | Exact minimum positive sample size for a nonempty row family |

The [related Paper 5](../../reconstruction/2026-12-22/DELAY.md) studies simultaneous bounds for individual words. The eight statements above are separate from the 720 comparison targets of the [six-paper series](../../reconstruction/2026-12-22/).

## Verify this edition

The [registered proof commit](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3) identifies the manuscript by the SHA-256 of `main.tex` in [formalization.yaml](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/formalization.yaml). Both the [Hexagon source](https://hexagonmath.org/src/2612.06621v1) and the original TeX upload give `780900cbe2535f4161c71e969032e98f572cab786e92db67cd7c2d7ca1581c79`. The PDF here is the [stamped Hexagon edition](https://hexagonmath.org/pdf/2612.06621v1).

From the repository root, run `sha256sum -c verification/records/integer-delay.sha256` to check this directory. The [local comparison report](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/verification/report.json) and [kernel replay log](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/verification/checker.log) are included in the proof ZIP. The formal checks and automated review do not constitute human peer review.

Michael J Reale directed the research. The paper credits ChatGPT Astra and OpenAI Codex GPT-6 for assistance with the arguments, Lean proofs, literature checks and writing. [Paper under CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Lean proof under Apache 2.0](https://github.com/graviterra/mathematics/blob/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3/LICENSE)
