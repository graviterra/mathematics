# Graviterra · Lean statements and proof projects

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 25 December 2026

[Six manuscripts](../README.md) · [Theorem index](../target-index.csv) · [Projects](../projects.csv) · [Source revisions](commits.csv) · [Receipts](../records/kernel-checks.md) · [Proof repository](https://github.com/graviterra/reconstruction-proofs/tree/0a31b897e42214b401f16b8c2016bc6dfe491e4f)

The proof repository contains 79 projects with 720 distinct compared declarations. The [catalogue](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/CATALOGUE.md) lists every project. Follow the [revision index](commits.csv) to reproduce each comparison at its exact commit. The revised [Paper 2 comparison](prediction.md) replaces the earlier statement of the prediction rate. [Paper 4](composition.md#quotient-lattice-contacts-and-the-strict-determinant-obstruction) adds one comparison for a common example satisfying both determinant bounds. The [formal supplements](composition.md#formal-supplements-of-24-december) include 17 comparisons on least generators, panel stability and feasible prices, 14 on sharp two-probe bounds and 17 on parity classes and lattice optimization. One further comparison gives the [four-probe maxima](composition.md#four-probe-attainment-at-29-and-all-budgets-from-38) with explicit witnesses at the stated budgets.

The revised Paper 4 guides explain [strict wins and tied maxima in the doubling example](composition.md#independent-composition-decoding-panels-and-first-wins) and the [private wins required by `Exits`](composition.md#simultaneous-next-wins-normalized-frequencies-and-affine-rank). The 30 statements and their proofs are unchanged.

The [15 updated guides](../VERIFICATION.md#hosted-preflight) cover 92 statements in Paper 4 and 56 in Paper 5. They distinguish [conditional and direct proofs for three probes](composition.md#a-direct-lattice-proof-for-three-probes), [panel construction and optimality](composition.md#constructing-efficient-measurement-panels-in-dimensions-at-least-two), and [subset and multiset tests on forests](delay.md#the-forest-theorem-for-words-with-multiplicity). The 148 statements are included in the totals below.

The [score guide](composition.md#sharp-stabilization-and-integer-realization-for-two-probes) separates five comparisons for any finite probe set in Paper 4, §§10–12, from the fourteen two-probe comparisons in the supplement. The same 19 statements appear in the count for Paper 4 below.

The [rigidity guide](composition.md#rigidity-of-the-first-wins-at-even-budgets) explains how the seven comparisons in §§17–18 relate signed coordinates to nonnegative counts. It distinguishes the signs that suffice for rigidity from the stronger signs attained by an integer table.

| Paper | Projects | Compared declarations | Proof guide |
|---|---:|---:|---|
| 1 · [Scalar exchange](../exchange/article.pdf) | 2 | 9 | [Proofs](exchange.md) · [File digests](exchange.sha256) |
| 2 · [Fractional prediction](../prediction/article.pdf) | 2 | 6 | [Proofs](prediction.md) · [File digests](prediction.sha256) |
| 3 · [One subspace](../probe/article.pdf) | 1 | 1 | [Proofs](probe.md) · [File digests](probe.sha256) |
| 4 · [Independent composition](../composition/article.pdf) | 65 | 580 | [Proofs](composition.md) · [File digests](composition.sha256) |
| 5 · [Weighted paths](../delay/article.pdf) | 8 | 71 | [Proofs](delay.md) · [File digests](delay.sha256) |
| 6 · [Tensor powers](../tensors/article.pdf) | 1 | 53 | [Proofs](tensors.md) · [File digests](tensors.sha256) |
| **Total** | **79** | **720** | [All statements](../target-index.csv) |

## Verification scope

Every named declaration passed the local sandboxed Comparator with Lean’s kernel, NanoDa and con-ron. Separate replay covered 1,786 supporting module instances and 79 Solution roots. Projects can share modules. Each digest list covers the statements, compared proof files, configuration, metadata and verification records relative to the proof repository. The per-project manifests cover the complete dependencies within each project.

The [verification instructions](../VERIFICATION.md#checking-the-files) specify the twelve commits for checking the source digests. All 79 initial projects passed the [hosted preflight](../VERIFICATION.md#hosted-preflight). The [evidence ZIP](../records/hosted-preflight.zip) contains those initial reports. Registration and external review are separate decisions. The companion [integer-delay equality](https://hexagonmath.org/2612.06621v1) has its own [formalization](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3). [Eight statements](../../../integer-delay/2026-12-23/#eight-formal-statements) · [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000173&version=1)
