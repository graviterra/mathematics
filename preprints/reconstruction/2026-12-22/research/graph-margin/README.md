# Graviterra · Weighted graph margins

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 5](../../delay/article.pdf) · [Current sources](../../delay/source/article.tex) · [Graph results](../../DELAY.md) · [Earlier precedent review](precedent.md) · [Verification and replay](verification.md)

The joint margin is the reciprocal of the minimum weighted path sum. The revised paper also proves simultaneous expected bounds for arbitrary finite graphs. The separate [integer-delay equality](https://hexagonmath.org/2612.06621v1) settles the minimum length under unequal gains.

This archive retains the early formal development.

* [Lean source](TetraStereo/Replication) contains the 56 local proof modules. The [extrema](TetraStereo/Replication/GraphExtrema.lean) and [pentagon](TetraStereo/Replication/GraphPentagon.lean) are convenient starting points.
* [Evidence](evidence) contains the two build plans, replay logs, module lists, source hashes and [133 distinct axiom reports](evidence/Axioms.log).
* [SHA256SUMS](SHA256SUMS) covers the other files in the archive. Use the instructions in [verification.md](verification.md) for independent replay in a prepared TetraStereo checkout.
