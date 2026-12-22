# Palomar projects and verification

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Series](../README.md) · [All 995 modules](../modules.csv) · [Pinned Stereolib source](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo) · [Palomar submission guide](https://palomar-registry.org/how-to-submit) · [Mechanical requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

Six standalone Lean 4.37.1 projects cover **eight theorem statements**. Local Comparator matched each independent statement to its proof and accepted the axiom check and all three kernel reports from Lean, NanoDa and con-ron. These checks apply to the statements listed below. No Palomar submission, registration or external review is recorded.

| Paper | Checked result | Statements | Pinned files |
|---:|---|---:|---|
| 1 | [Projected rank estimate and equality case](exchange.md) | 1 | [Project](https://github.com/graviterra/mathematics/tree/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554) · [Statement](https://github.com/graviterra/mathematics/blob/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554/TetraStereo/Proof.lean) · [Report](https://github.com/graviterra/mathematics/blob/fa910acc8b7fe69b9bc1b9d01f357b4e6d05b554/verification/report.json) |
| 2 | [Sharp convex band and calibration at 12/5](prediction.md) | 1 | [Project](https://github.com/graviterra/mathematics/tree/b08cfb343ef678737d0dae3be927ccf8454b0598) · [Statement](https://github.com/graviterra/mathematics/blob/b08cfb343ef678737d0dae3be927ccf8454b0598/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/b08cfb343ef678737d0dae3be927ccf8454b0598/TetraStereo/Proof.lean) · [Report](https://github.com/graviterra/mathematics/blob/b08cfb343ef678737d0dae3be927ccf8454b0598/verification/report.json) |
| 3 | [Graph images modulo constants](probe.md) | 1 | [Project](https://github.com/graviterra/mathematics/tree/0d26e67c32f6212040c60870f96f7b9da27db3d1) · [Statement](https://github.com/graviterra/mathematics/blob/0d26e67c32f6212040c60870f96f7b9da27db3d1/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/0d26e67c32f6212040c60870f96f7b9da27db3d1/TetraStereo/Proof.lean) · [Report](https://github.com/graviterra/mathematics/blob/0d26e67c32f6212040c60870f96f7b9da27db3d1/verification/report.json) |
| 4 | [Anti-exchange, least generators and score realization](composition.md) | 2 | [Project](https://github.com/graviterra/mathematics/tree/96a404ede3e435c7c9283b697e684f84f252959a) · [Statement](https://github.com/graviterra/mathematics/blob/96a404ede3e435c7c9283b697e684f84f252959a/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/96a404ede3e435c7c9283b697e684f84f252959a/TetraStereo/Proof.lean) · [Report](https://github.com/graviterra/mathematics/blob/96a404ede3e435c7c9283b697e684f84f252959a/verification/report.json) |
| 5 | [Optimal margin, ordered word and integer target bound](delay.md) | 1 | [Project](https://github.com/graviterra/mathematics/tree/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d) · [Statement](https://github.com/graviterra/mathematics/blob/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d/TetraStereo/Proof.lean) · [Report](https://github.com/graviterra/mathematics/blob/0f6ecbfe7dde8c6d9e5418bddc6a0913eb4c493d/verification/report.json) |
| 6 | [Tensor recovery and classification for finite families](tensors.md) | 2 | [Project](https://github.com/graviterra/mathematics/tree/65bde71894fac248a973b0425136eba18bdd3d41) · [Statement](https://github.com/graviterra/mathematics/blob/65bde71894fac248a973b0425136eba18bdd3d41/Challenge.lean) · [Proof](https://github.com/graviterra/mathematics/blob/65bde71894fac248a973b0425136eba18bdd3d41/TetraStereo/Proof.lean) · [Report](https://github.com/graviterra/mathematics/blob/65bde71894fac248a973b0425136eba18bdd3d41/verification/report.json) |

## How to use the projects

Use the [full commit list](commits.csv) to identify each revision of the [Mathematics repository](https://github.com/graviterra/mathematics). The project link opens the standalone revision with the Lake files at its root. Each one contains its own Challenge, Solution, comparator.json, formalization.yaml, source checksums and verification record. The intentional holes occur only in the statement file. The proof modules have none. Each project lists the same three permitted axioms, propext, Classical.choice and Quot.sound.

The public byline credits both collaborators. The structured metadata identifies the human author and responsible maintainer, names the AI collaborator and describes automation. Submission requires the responsible contributor’s authorization and proof of repository access under the linked registry instructions.

## Earlier source inventories

The following 21 declarations reflect the earlier Lean 4.28.0 research plan. The eight verified statements combine or specialize some of that work and include other results from the same papers. The counts cannot be subtracted to measure progress. Each dossier distinguishes the new comparison from the original inventory. The source checksums in this table refer to the earlier files in Mathematics, which match the pinned Stereolib sources.

| Dossier | Proposed targets | Local source union | Lines | Manifest |
|---|---:|---:|---:|---|
| [Convex geometry and least generators](composition.md) | 2 | 4 | 446 | [SHA-256](composition.sha256) |
| [Tensor powers and laws](tensors.md) | 4 | 20 | 1,644 | [SHA-256](tensors.sha256) |
| [Weighted paths, delay and the gap alternative](delay.md) | 8 | 54 | 5,672 | [SHA-256](delay.sha256) |
| [Exchange and maximal distance](exchange.md) | 2 | 84 | 10,654 | [SHA-256](exchange.sha256) |
| [One probe and error radius](probe.md) | 3 | 153 | 17,469 | [SHA-256](probe.sha256) |
| [Degree law and twelve copies](prediction.md) | 2 | 250 | 26,983 | [SHA-256](prediction.sha256) |

The 21 targets use 364 distinct local modules. Counts overlap. The line counts above cover whole dependency sets. Palomar applies its source length restriction to individual files. The selected targets do not exhaust the results linked from the manuscripts. In particular the new simultaneous split obstruction and the star and forest results in the delay paper are written proofs.

## Checking a dossier

From the root of the Mathematics checkout run the following command for the first dossier. The five other manifest files work the same way.

~~~sh
sha256sum --check --quiet preprints/reconstruction/2026-12-22/palomar/composition.sha256
~~~
