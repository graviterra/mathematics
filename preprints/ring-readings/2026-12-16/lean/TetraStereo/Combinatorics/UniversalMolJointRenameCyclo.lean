import TetraStereo.Combinatorics.UniversalMolJointRenameSingle
import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesCyclo

/-!
# Eight labelled classes, one class under the full expanded graph group
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage

open Source.Replay

set_option maxHeartbeats 4500000 in
theorem hydrogen_moves : includes Hydrogens.scheme "C1CC1" = true := by
  decide +kernel

theorem cyclopropane :
    (Source.runM (triangle []) true "C1CC1").out = .finite 8 ∧
    (runM (triangle []) true "C1CC1").out = .finite 1 :=
  ⟨Cyclo.triangle_count,runM_one Hydrogens.scheme _ Cyclo.compiled hydrogen_moves
    ⟨Hydrogens.realized,fun _ _ => Hydrogens.related⟩⟩

assert_kernel_only hydrogen_moves
assert_kernel_only cyclopropane
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
