# One chain represents every joint rate pattern

[All studies](../) · [Lean entry point](../lean/TetraStereo/Combinatorics/UniversalRayResults.lean) · [Reproduction package](reproduction.zip) · [Checksums](../../../../verification/records/ring-observations.sha256)

For n polynomial measurements, a fixed chain of n + 1 four-site rings at a flat reference pose represents all attainable joint rates. Two extra polynomial readings encode the source constraints. Their orders must agree. For supplied positive integer lifts the proof also gives an exact test at a chosen scale. A general finite grid can miss an obstruction.

The transfer preserves joint rates. It need not preserve the molecular graph or energetics. The source archive contains the example defeating unscaled sampling in `UniversalRayUnscaled.lean` and the precise hypotheses in `UniversalRayResults.lean`.

## Selected statements

Names are relative to `TetraStereo.Combinatorics.Universal`.

- [`Ray.classification`](../lean/TetraStereo/Combinatorics/UniversalRayResults.lean#L21)
- [`Ray.snapshot`](../lean/TetraStereo/Combinatorics/UniversalRayResults.lean#L39)

## Reproduction

Extract the ZIP in its own directory. Run `sha256sum --check --quiet SHA256SUMS` there. The enclosed README gives the study guide, dependencies and replay instructions. The successful bounded build is recorded in `reports/UniversalRayResults.log`. The linked entry point contains 43 direct kernel-authority checks. The archive supplies its dependencies within the project. These checks can repeat and do not count distinct theorems.
