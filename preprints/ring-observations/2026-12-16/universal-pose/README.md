# Do three poses settle a common orientation?

[All studies](../) · [Lean entry point](../lean/TetraStereo/Combinatorics/UniversalPoseResults.lean) · [Reproduction package](reproduction.zip) · [Checksums](../../../../verification/records/ring-observations.sha256)

With ordered carriers, a fixed frame, positive angular margin and exact bond axes, three poses suffice to test a family. With allowed axial error, arbitrarily many poses can each be essential.

## Selected statements

Names are relative to `TetraStereo.Combinatorics.Universal`.

- [`Pose.Duo.unbounded`](../lean/TetraStereo/Combinatorics/UniversalPoseDuoResult.lean#L72)

## Reproduction

Extract the ZIP in its own directory. Run `sha256sum --check --quiet SHA256SUMS` there. The enclosed README gives the study guide, dependencies and replay instructions. The successful bounded build is recorded in `verification/modules/UniversalPoseResults.log`. The linked entry point contains 48 direct kernel-authority checks. The archive supplies its dependencies within the project. These checks can repeat and do not count distinct theorems.
