import TetraStereo.Combinatorics.UniversalMolJointRenameCollisionTransfer
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldWidth

/-!
# Continuous measurements on the strict four-cycle

If equality of readings is rationally definable on valid pairs, then a
continuous scalar fails to separate even the checked algebraic replays.
The two solutions remain inequivalent after every rotation or reversal
of the cycle labels.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
open HexagonStrip HexagonCage Universal Identify Moment Source.Four Source.Four.Fold

variable {f : Map4 → ℝ}

theorem four (cont : ContinuousOn f (Realizes rows)) (rule : Definable rows f) :
    ∃ p q, Replays rows p ∧ Replays rows q ∧ Algebraic p ∧ Algebraic q ∧
      f p = f q ∧ ¬ Related ringGroup p q := by
  have neg := mt (separation_iff ringGroup rule).mpr (no_scalar cont)
  push Not at neg
  exact neg

theorem energy (e : Expr (Coord (Fin 4))) :
    ∃ p q, Replays rows p ∧ Replays rows q ∧ Algebraic p ∧ Algebraic q ∧
      e.eval (encode p) = e.eval (encode q) ∧ ¬ Related ringGroup p q :=
  four (expr_continuous e).continuousOn (expr_definable rows e)

assert_kernel_only four
assert_kernel_only energy

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
