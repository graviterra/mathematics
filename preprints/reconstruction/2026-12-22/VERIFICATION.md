# Graviterra verification record

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · 22 December 2026

[Six papers](README.md) · [Complete source list](modules.csv) · [Earlier notes](research/README.md) · [Palomar inventories](palomar/README.md) · [Edition checksums](../../../verification/records/reconstruction.sha256)

## Lean 4.37.1 comparisons

The [six new projects](palomar/README.md) each have a separate public Git revision. The [commit list](palomar/commits.csv) records the full hashes, eight declaration names, comparison report digests and matching Hexagon archive digests. These statements cover selected results from each paper. The scope of each comparison appears in its dossier. The [cut supplement](CUTS.md) is a separate written argument.

For each project, the bounded helper checked a one-module plan, then built the proof under an 8 GiB aggregate limit with swap disabled. The independent statement and solution were built and exported separately. Local Comparator checked declaration equality and axiom use, then obtained successful reports from Lean, NanoDa and con-ron. Only the statement files have deliberate proof holes. Build and export entries in Comparator are marked skipped because the runner supplied the two exports. Each revision records their SHA-256 digests. There is no registry receipt in this edition.

## Manuscripts and earlier Lean 4.28.0 evidence

The six PDFs span 86 pages. The research sources and the extracted Hexagon sources were each compiled independently with pdfLaTeX and shell escape disabled. The text extracted from the research PDFs matched the corresponding clean rebuilds. Page counts matched between the two byline formats. The composition figures are included with both source formats.

The source inventory contains **995 distinct local Lean modules**. A static comparison checked names, imports, recorded hashes and the existing replay logs. All **833 modules** in the [Stereolib revision](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2) have matching replay records and source bytes. Every local import in this set stays inside it. Stereolib’s source-tree checker passed after integration with the concurrent branch update.

| Scope | Recorded replay | Outside this replay set |
|---|---:|---:|
| Gaussian intrinsic archive, including the probe and tensor results | 673 | 162 |
| Gaussian noise | 28 | 0 |
| Controlled histories | 6 | 0 |
| Independent composition, quantitative geometry, graphs and delay | 126 | 0 |
| **Unique modules** | **833** | **162** |

The table counts the eleven collections in [research](research/README.md). The older [archival supplement](antecedents/README.md) keeps two independent projects separate because one module name is reused with a different implementation. The [focused graph draft](research/graph-margin/verification.md) contributes two new modules after deduplication.

The [Gaussian checkpoint](research/gaussian-intrinsic/CHECKPOINT.md) records 32 overlapping snapshots and 2,787 distinct axiom reports. These counts apply to the 673-module subset. The [controlled histories](research/gaussian-explainer/history-first/README.md), [classification](research/replication-reconstruction/lean/README.md), [extensions](research/quantitative-extensions/verification.md), [unrestricted delay](research/unrestricted-delay/verification.md) and [dichotomy](research/delay-dichotomy/verification.md) have their own evidence. The module table gives a source manifest for each recorded module. The subject column is for navigation, while the dependency column follows actual local imports of the selected targets.

For the archive we used the saved Lean 4.28.0 records without repeating those builds or kernel replays. No single combined build of the entire 995-module archive is claimed. Files outside the replay set include both compilation-only results and work in progress. Replay checks formal declarations against their imports. Manuscript arguments, historical priority and external expert review are distinct questions.

## Important boundaries

* The full-space interval example is recorded as compiled. Its combined replay stopped during the build. The proposed representation of the whole triangle by one isometric family is an open target.
* The probe works within each specified coefficient action. A numerical image rank alone cannot decode a rational function.
* Finite realization is for the specified fixed-alternative additive rule. The classification, quantitative results, experiments and conjectures have different evidence.
* In Paper 5, Proposition 14 and Theorems 15 and 17 are written arguments. The earlier gap dichotomy does not settle the general integer question.
* Paper 6 records the nonempty-family convention. The direct interpolation proof and the proof paths in Lean need not coincide.

## Preservation and reproduction

The research edition retains earlier evidence locally without modification. In the research folder we supplied missing Graviterra credits in 19 Markdown files and replaced the absolute checkout prefix in 16 log files with a placeholder. The affected file inventories were regenerated in the public copies, including the embedded history archive. All 4,282 entries in 76 historical checksum files were checked after this change. Lean sources, scripts and project metadata agree byte for byte with the supplied exports. No replay was generated by editing a log.

Run the following commands from the Mathematics repository root to verify the complete series and one selected dossier.

~~~sh
sha256sum --quiet --check verification/records/reconstruction.sha256
sha256sum --quiet --check preprints/reconstruction/2026-12-22/palomar/delay.sha256
~~~

The first manifest covers the series tree. The repository-wide [manifest](../../../verification/SHA256SUMS) covers the series manifest itself. Historical replay scripts expect the original bounded-build helper and a prepared checkout with pinned dependencies. Inspect their requirements and the build plan before any replay.
