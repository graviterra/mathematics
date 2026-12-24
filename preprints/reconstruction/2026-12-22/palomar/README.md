# Graviterra · Lean statements and proof projects

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Six manuscripts](../README.md) · [Theorem index](../target-index.csv) · [Projects](../projects.csv) · [Source revisions](commits.csv) · [Receipts](../records/kernel-checks.md) · [Proof repository](https://github.com/graviterra/reconstruction-proofs/tree/19fb24a74b72a445895a92bc0326f9a46cd83014)

The proof repository contains 79 projects with 688 distinct compared declarations. The [catalogue](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/CATALOGUE.md) lists every project. Follow the [revision index](commits.csv) to reproduce each comparison at its exact commit. The revised [Paper 2 comparison](prediction.md) replaces the earlier statement of the prediction rate. [Paper 4](composition.md#quotient-lattice-contacts-and-the-strict-determinant-obstruction) adds one comparison for a common example satisfying both determinant bounds. The [formal supplements](composition.md#formal-supplements-of-24-december) add 17 comparisons on least generators, panel stability and feasible prices.

| Paper | Projects | Compared declarations | Proof guide |
|---|---:|---:|---|
| 1 · [Scalar exchange](../exchange/article.pdf) | 2 | 9 | [Proofs](exchange.md) · [File digests](exchange.sha256) |
| 2 · [Fractional prediction](../prediction/article.pdf) | 2 | 6 | [Proofs](prediction.md) · [File digests](prediction.sha256) |
| 3 · [One subspace](../probe/article.pdf) | 1 | 1 | [Proofs](probe.md) · [File digests](probe.sha256) |
| 4 · [Independent composition](../composition/article.pdf) | 65 | 548 | [Proofs](composition.md) · [File digests](composition.sha256) |
| 5 · [Weighted paths](../delay/article.pdf) | 8 | 71 | [Proofs](delay.md) · [File digests](delay.sha256) |
| 6 · [Tensor powers](../tensors/article.pdf) | 1 | 53 | [Proofs](tensors.md) · [File digests](tensors.sha256) |
| **Total** | **79** | **688** | [All statements](../target-index.csv) |

## Verification scope

Every named declaration passed the local sandboxed Comparator with Lean’s kernel, NanoDa and con-ron. Separate replay covered 1,783 supporting module instances and 79 Solution roots. Projects can share modules. Each digest list covers the statements, compared proof files, configuration, metadata and verification records relative to the proof repository. The per-project manifests cover the complete dependencies within each project.

The [verification instructions](../VERIFICATION.md#checking-the-files) specify the five revisions for checking the source digests. All 79 initial projects passed the [hosted preflight](../VERIFICATION.md#hosted-preflight). The [evidence ZIP](../records/hosted-preflight.zip) contains those initial reports. Registration and external review are separate decisions. The companion [integer-delay equality](https://hexagonmath.org/2612.06621v1) has its own [formalization](https://github.com/graviterra/mathematics/tree/95ee6f9ea5f17c69b340275c7c0a0652d7a280b3).
