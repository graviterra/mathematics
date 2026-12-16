# Checking the manuscript and the Lean sources

The [paper](universal-reconstruction.pdf) and its [verification guide](verification.md) accompany 148 Lean modules. The [36 checked targets](lean/checked-targets.sha256) share 112 additional local dependencies. All 148 source files retain their original paths under [lean/](lean/). The [toolchain](lean/lean-toolchain) and [dependency manifest](lean/lake-manifest.json) pin the versions used for verification. External libraries, caches, build helpers and unrelated parts of Stereolib are omitted.

## Check the files offline

Run the following from the directory containing this file. The first command checks the contents of the inspection package. The second checks the target sources against their recorded build hashes.

```sh
sha256sum --check SHA256SUMS
(cd lean && sha256sum --check checked-targets.sha256)
```

The contents manifest excludes itself and the enclosing ZIP. The [external checksum record](https://github.com/graviterra/mathematics/blob/main/verification/records/reversible-reconstruction.sha256) identifies both the PDF and ZIP for this edition. File integrity and formal verification are separate checks.

## Recheck the Lean targets

Use a full [Stereolib checkout](https://github.com/graviterra/stereolib) containing the matching sources. Follow its [build guide](https://github.com/graviterra/stereolib/blob/main/BUILDING.md) for the toolchain and aggregate memory controls. From the root of that checkout, verify the source files against this package’s `lean/checked-targets.sha256` before comparing proof results. The following command only inspects the dependency plan.

```sh
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolPortDoubling \
  --module TetraStereo.Combinatorics.UniversalMolPortOptimalReal \
  --module TetraStereo.Combinatorics.UniversalMolPortExample \
  --module TetraStereo.Combinatorics.UniversalMolPortBranch
```

Check that the selected targets appear in the plan. Run the build with the same helper and selected targets under an enforced memory limit covering the full process tree. If the host cannot enforce this limit, stop at the static checks. The [verification record](verification.md#verification-record) describes the original checks.

## Typeset the paper

The [TeX source](typesetting/universal-reconstruction.tex) loads [the text](typesetting/content.tex) and the two vector figures in the same directory. Run the TeX engine there with Liberation Serif, Lato and DejaVu Sans Mono available. The supplied PDF used Tectonic. The editable [Markdown manuscript](README.md) displays the same figures as SVGs.

The [software license](lean/LICENSE) covers the Lean sources. See the [collection’s license guide](https://github.com/graviterra/mathematics/blob/main/CITATION.md#licenses-by-material) for the writing, figures and third-party materials.
