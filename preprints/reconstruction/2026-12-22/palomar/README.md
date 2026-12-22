# Palomar preparation

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Series](../README.md) · [All 995 modules](../modules.csv) · [Pinned Stereolib source](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo) · [Palomar submission guide](https://palomar-registry.org/how-to-submit) · [Mechanical requirements](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

**Status** — Six source inventories for prospective registrations. No submission, registry number or Comparator result is claimed. Each dossier links the exact source lines and the modules needed for its selected declarations. The checksums cover the archived Lean files in Mathematics. These same files appear byte for byte at the pinned Stereolib revision.

| Dossier | Proposed targets | Local source union | Lines | Manifest |
|---|---:|---:|---:|---|
| [Convex geometry and least generators](composition.md) | 2 | 4 | 446 | [SHA-256](composition.sha256) |
| [Tensor powers and laws](tensors.md) | 4 | 20 | 1,644 | [SHA-256](tensors.sha256) |
| [Weighted paths, delay and the gap alternative](delay.md) | 8 | 54 | 5,672 | [SHA-256](delay.sha256) |
| [Exchange and maximal distance](exchange.md) | 2 | 84 | 10,654 | [SHA-256](exchange.sha256) |
| [One probe and error radius](probe.md) | 3 | 153 | 17,469 | [SHA-256](probe.sha256) |
| [Degree law and twelve copies](prediction.md) | 2 | 250 | 26,983 | [SHA-256](prediction.sha256) |

The 21 targets use 364 distinct local modules. Counts overlap. The line counts above cover whole dependency sets. Palomar applies its source length restriction to individual files. The selected targets do not exhaust the results linked from the manuscripts. In particular the new simultaneous split obstruction and the star and forest results in the delay paper are written proofs.

## Migration sequence

Begin with the four-module characterization in [Realize](composition.md). It isolates the score model from the Gaussian development. The tensor statements can follow independently. For the three Gaussian papers, migrate shared arithmetic definitions once and reuse that revision. Review which definitions are public before using any of these statements as independent challenges.

1. Build an isolated public revision from the indicated files and their pinned dependencies. The research exports use Lean 4.28.0. Recheck Palomar’s supported release window at packaging time. Port to the required Lean module system throughout the submitted repository, including explicit imports and visibility. Neither research repository’s main branch is a submission project.
2. State each claim independently in a short Challenge using only the permitted imports. Include the definitions needed to make hypotheses and quantifiers auditable. Prepare a separate Solution with the exact comparison targets.
3. Add the toolchain, Lake configuration, locked dependencies, comparator.json and formalization.yaml for the selected revision. Follow current policy for contributor identities, publication URLs, licenses, classifications, automation, checking and review disclosures. Record the AI collaboration. Leave personal attestations to the submitting contributor.
4. Rebuild in a bounded environment. Check source equality, axiom use and independent kernel replay after porting. Run the required Comparator workflow and inspect the rendered Challenge for correspondence with the paper.
5. Pin the complete submission revision by its full 40-character Git commit. The Stereolib hash here identifies the pre-port sources only. Record a registration number only after the registry issues it.

## Checking a dossier

From the root of the Mathematics checkout run the following command for the first dossier. The five other manifest files work the same way.

~~~sh
sha256sum --check --quiet preprints/reconstruction/2026-12-22/palomar/composition.sha256
~~~
