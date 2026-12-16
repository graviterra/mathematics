# Ring exchanges, prime clocks and parity

[All studies](../) · [Lean entry point](../lean/TetraStereo/Combinatorics/UniversalRecoverResults.lean) · [Reproduction package](reproduction.zip) · [Checksums](../../../../verification/records/ring-observations.sha256)

Four pooled counts recover a period after 29 changes on 210 sites. The companion studies treat cyclic exchanges, an analytic model of prime clocks and a stochastic parity experiment. The analytic expansion and threshold bounds enter as hypotheses. The simulation supplies numerical evidence. No proof of the Riemann hypothesis is claimed.

## A later result settles the fixed-count question

The preserved recovery draft asks how many counts are necessary. The [three-count result](../../../ring-witnesses/2026-12-16/) now settles that question for **fixed** times on 210 sites. The two-count obstruction uses a separate finite certificate. The adaptive minimum is a different question.

[Recovery paper](recovery.pdf) · [Exchange model](ring-exchanges.pdf) · [Exchange proofs](../lean/TetraStereo/Combinatorics/UniversalNerveResults.lean) · [Prime clocks](prime-memory.pdf) · [Conditional analysis](../lean/TetraStereo/Combinatorics/UniversalErasureResults.lean) · [Parity experiment](parity.pdf)

## Reproduction

Extract the ZIP in its own directory. Run `sha256sum --check --quiet SHA256SUMS` there. The enclosed README gives the study guide, dependencies and replay instructions. The successful bounded build is recorded in `proofs/reports/UniversalRecoverResults.log`. The linked entry point contains 50 direct kernel-authority checks. The archive supplies its dependencies within the project. These checks can repeat and do not count distinct theorems.
