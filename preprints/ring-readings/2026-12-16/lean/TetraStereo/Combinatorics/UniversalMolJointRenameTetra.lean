import TetraStereo.Combinatorics.UniversalMolJointRenameSingle
import TetraStereo.Combinatorics.UniversalMolJointRenameExamplesTetra

/-!
# Same spatial constraints, different choices of labels
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage

open Source.Replay

set_option maxHeartbeats 1500000 in
theorem phosphorus_moves : includes Phosphorus.scheme "P12P3P1P23" = true := by
  decide +kernel

theorem tetrahedron :
    (Source.runM unitBonds true "P12P3P1P23").out = .finite 2 ∧
    (runM unitBonds true "P12P3P1P23").out = .finite 1 :=
  ⟨cage_count,runM_one Phosphorus.scheme _ Triad.Tetra.compiler phosphorus_moves
    ⟨Phosphorus.realized,fun _ _ => Phosphorus.related⟩⟩

theorem four_cycle : (runM Source.Four.plan true "S1SSS1").out = .infinite :=
  (same_infinite _ _ _).mpr Source.Four.infinite

assert_kernel_only phosphorus_moves
assert_kernel_only tetrahedron
assert_kernel_only four_cycle
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
