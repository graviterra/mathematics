# Which returns have a common witness?

[All studies](../) · [Lean entry point](../lean/TetraStereo/Combinatorics/UniversalInternalResults.lean) · [Reproduction package](reproduction.zip) · [Checksums](../../../../verification/records/ring-observations.sha256)

The model has primitive orbits of lengths log 2 and log 3. Their lengths add to log 6. The corresponding product contributes to a zeta function even though no single state returns at that positive time. The distinction matters when separate records are used to infer one shared event.

## Selected statements

Names are relative to `TetraStereo.Combinatorics.Universal`.

- [`Price.Internal.observation_equivalence`](../lean/TetraStereo/Combinatorics/UniversalInternalResults.lean#L19)

## Reproduction

Extract the ZIP in its own directory. Run `sha256sum --check --quiet SHA256SUMS` there. The enclosed README gives the study guide, dependencies and replay instructions. The successful bounded build is recorded in `reports/UniversalInternalResults.log`. The linked entry point contains 87 direct kernel-authority checks. The archive supplies its dependencies within the project. These checks can repeat and do not count distinct theorems.
