# Graviterra · Prediction and fractional degree in Gaussian rank geometry

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 2](../prediction/article.pdf) · [Coverage](../COVERAGE.md) · [Series](README.md) · [Source digests](prediction.sha256)

This paper has 6 compared declarations in 2 projects. Each declaration below links directly to its proof source. The independent statement files specify the complete hypotheses.

## Fractional degree and intrinsic readout optimization on complete rank diagrams

[02-cutoff](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/verification/checker.log)

- [`Graviterra.General.Reach.degree_law`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/TetraStereo/Gaussian/AbstractUniversal.lean)
- [`Graviterra.General.Reach.Signal.readout_optimization`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/TetraStereo/Gaussian/AbstractSignal.lean)
- [`Graviterra.General.Reach.matrix_rules`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/TetraStereo/Gaussian/RationalExperiments.lean)
- [`Graviterra.General.Reach.matrix_experiment`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/TetraStereo/Gaussian/RationalExperiments.lean)
- [`Graviterra.General.Reach.matrix_bound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff/TetraStereo/Gaussian/RationalExperiments.lean)

## Operational prediction and exact uncertainty within one Gaussian orbit

For a mark with an arithmetic graph that preserves the observed relations, the prediction rate is the least nonnegative constant valid for every quotient test. The revised theorem proves that 1 is admissible, that the rate lies in [0, 1] and that it attains the infimum. These hypotheses match the [definition in Paper 2](../prediction/source/article.tex#L109-L126). Bijectivity enters the later classification of marks with the specified integer readings. The [hosted preflight](https://github.com/graviterra/reconstruction-proofs/actions/runs/51490002338) passed. Its [original artifact](../records/02-prediction-preflight.zip) contains the mechanical report.

[02-prediction](https://github.com/graviterra/reconstruction-proofs/tree/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction/verification/checker.log)

- [`Graviterra.Reconstruction.OperationalData.gaussian_extended`](https://github.com/graviterra/reconstruction-proofs/blob/d2729cc304ca1a771efee10ecec047e76c968549/02-prediction/TetraStereo/Gaussian/Extended.lean)
