# Graviterra verification record

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Six papers](README.md) · [Claim map](COVERAGE.md) · [Project list](projects.csv) · [Target index](target-index.csv) · [Kernel receipts](records/kernel-checks.md) · [Edition checksums](../../../verification/records/reconstruction.sha256)

## Current formal statements

The [current Lean 4.37.1 proof collection](palomar/commits.csv) contains **79 projects with 671 different comparison targets**. The [six proof guides](palomar/README.md) identify each declaration, its independent statement, the corresponding proof and the reports. See the [coverage map](COVERAGE.md) for the hypotheses, auxiliary results and scope of the correspondence with the papers.

All targets passed the local sandboxed Comparator with Lean’s kernel, NanoDa and con-ron. The permitted axioms are propositional extensionality, choice and quotient soundness. Independent replays cover 1,732 supporting module instances and 79 Solution roots. A module used in several projects contributes several instances. The [receipts](records/kernel-checks.md) cover 26 new projects with 91 targets and 51 projects with 562 revalidated targets. Two revised projects account for the other 18 comparisons, one in [Paper 2](palomar/prediction.md) and 17 in [Paper 4](palomar/composition.md#quotient-lattice-contacts-and-the-strict-determinant-obstruction). The checks used retained caches. Registry acceptance and expert review are separate decisions.

## Hosted preflight

The [Paper 4 quotient preflight](https://github.com/graviterra/reconstruction-proofs/actions/runs/51615261413) checked all 17 [selected declarations](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/Challenge.lean), including the new rank-four example. Lean, con-ron and NanoDa accepted all 17. The [official artifact](records/04-quotient-preflight.zip) has SHA-256 digest `7335c50468d2f1214ffdfd7d4009785dda254f15fdc6d4f1c70582e83a911ea7`.

The [revised Paper 2 preflight](https://github.com/graviterra/reconstruction-proofs/actions/runs/51490002338) uses [the corrected statement](https://github.com/graviterra/reconstruction-proofs/blob/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction/Challenge.lean). Lean, con-ron and NanoDa accepted the revised theorem. Download the [official artifact](records/02-prediction-preflight.zip) for the full report. Its ZIP digest is `b8937a86998f1193c1bc2e9273ce33f72140455ef4e696b1a796eb28c5e25fbc` (SHA-256). The original runs below predate the revised comparisons.

All 79 projects passed the full Palomar workflow on the [audited source commit](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499) on 23 December 2026. Lean, con-ron in verified mode and NanoDa accepted all 670 selected declarations. The [four exact upper bounds](https://github.com/graviterra/reconstruction-proofs/actions/runs/51403270206) and the [combined classification](https://github.com/graviterra/reconstruction-proofs/actions/runs/51403051982) are included. The only warnings concern the preferred review size of 24 Challenge files.

The [public index](https://github.com/graviterra/reconstruction-proofs/blob/5d124762ab5d0fd86b5855e889ee4d3f555c8a95/hosted-checks.csv) gives the workflow link and SHA-256 digest for each report. The [evidence ZIP](records/hosted-preflight.zip) contains the original GitHub artifacts, report JSON, declaration lists and checksums. Extract it and run `sha256sum --check SHA256SUMS` in the extracted folder. The preflight is a mechanical check. Palomar reviews and registers each candidate separately.

## Additional checks and related work

The [smooth classification](SMOOTH.md) has an additional [independent numerical audit](independent-audit/README.md). The published [integer-delay equality](https://hexagonmath.org/2612.06621v1) has its own eight targets, outside the 671 here. See the [comparison of graph results](DELAY.md).

## Checking the files

From the root of this mathematics checkout, run

~~~sh
sha256sum --quiet --check verification/records/reconstruction.sha256
python3 -B verification/check.py
~~~

To check the file lists, use a fresh clone. The [revision index](palomar/commits.csv) pins each project. Check the two revised projects at their respective commits and the other 77 at the original commit. In the first command use the location of this mathematics checkout.

~~~sh
series=/path/to/mathematics/preprints/reconstruction/2026-12-22
git clone https://github.com/graviterra/reconstruction-proofs.git
cd reconstruction-proofs
git checkout --detach 654c1c689c39da5369dfa3bb295b27db235e8499
sha256sum --quiet --check SHA256SUMS
for name in exchange probe delay tensors
do
    sha256sum --quiet --check "$series/palomar/$name.sha256" || exit 1
done
grep -v '  02-prediction/' "$series/palomar/prediction.sha256" | sha256sum --quiet --check -
grep -v '  04-quotient/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
git checkout --detach d2729cc304ca1a771efee10ecec047e76c968549
sha256sum --quiet --check SHA256SUMS
grep '  02-prediction/' "$series/palomar/prediction.sha256" | sha256sum --quiet --check -
git checkout --detach 89f7eba73bda358a18dc6c7e479c5d1e9e17cf16
sha256sum --quiet --check SHA256SUMS
grep '  04-quotient/' "$series/palomar/composition.sha256" | sha256sum --quiet --check -
~~~

These commands check file integrity. The [project guides](palomar/README.md) link to evidence for the mathematical checks. The [two credit formats](HEXAGON.md) each span 92 pages. Each paper includes its TeX, PDF and a self-contained source archive.

## Development archive on Lean 4.28.0

The [module inventory](modules.csv) and [research notes](research/README.md) describe earlier development. Their replay counts are independent of the current target list.

The source inventory contains **995 distinct local Lean modules**. A static comparison checked names, imports, recorded hashes and the existing replay logs. All **833 modules** in the [Stereolib revision](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2) have matching replay records and source bytes. Every local import in this set stays inside it. Stereolib’s source-tree checker passed after integration with the concurrent branch update.

| Scope | Recorded replay | Outside this replay set |
|---|---:|---:|
| Gaussian intrinsic archive, including the probe and tensor results | 673 | 162 |
| Gaussian noise | 28 | 0 |
| Controlled histories | 6 | 0 |
| Independent composition, quantitative geometry, graphs and delay | 126 | 0 |
| **Unique modules** | **833** | **162** |

The table counts the eleven collections in [research](research/README.md). The older [archival supplement](antecedents/README.md) keeps two independent projects separate because one module name is reused with a different implementation. The [focused graph study](research/graph-margin/verification.md) contributes two new modules after deduplication.

The [Gaussian checkpoint](research/gaussian-intrinsic/CHECKPOINT.md) records 32 overlapping snapshots and 2,787 distinct axiom reports. These counts apply to the 673-module subset. The [controlled histories](research/gaussian-explainer/history-first/README.md), [classification](research/replication-reconstruction/lean/README.md), [extensions](research/quantitative-extensions/verification.md), [unrestricted delay](research/unrestricted-delay/verification.md) and [dichotomy](research/delay-dichotomy/verification.md) have their own evidence. The module table gives a source manifest for each recorded module. The subject column is for navigation, while the dependency column follows actual local imports of the selected targets.

For the archive we used the saved Lean 4.28.0 records without repeating those builds or kernel replays. No single combined build of the entire 995-module archive is claimed. Files outside the replay set include both compilation-only results and work in progress. Replay checks formal declarations against their imports. Manuscript arguments, historical priority and external expert review are distinct questions.
