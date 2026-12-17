import TetraStereo.Combinatorics.UniversalMolJointChordWork
import TetraStereo.Combinatorics.UniversalMolJointSolveMeter

/-!
# A total pose counter with a rational geometric shortcut

Only the public result uses none for infinitely many proper classes.
Internally quickM may decline, in which case the complete real solver
receives the unchanged original rows. Empty inputs use the same fallback.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

variable {n : ℕ} (cs : Rows n)

def attemptM : Meter (Option ℕ) :=
  if h : 0 < n then quickM ⟨0,h⟩ cs else unitOp none

theorem attempt_spec (k : ℕ) (h : (attemptM cs).out = some k) : count cs = some k := by
  unfold attemptM at h
  split at h
  · exact quick_correct _ cs k h
  contradiction

def acceleratedM : Meter (Option ℕ) :=
  (attemptM cs).next fun r => if r.isSome then unitOp r else countM cs

def acceleratedCost :=
  let a := if h : 0 < n then quickCost ⟨0,h⟩ cs else 1
  a + (if (attemptM cs).out.isSome then 1 else solveCost cs + (count cs).getD 0 + 2) + 1

theorem accelerated_spec :
    (acceleratedM cs).out = count cs ∧
    (acceleratedM cs).steps ≤ acceleratedCost cs := by
  have a : (attemptM cs).steps ≤ (if h : 0 < n then quickCost ⟨0,h⟩ cs else 1) := by
    unfold attemptM
    split
    · exact quick_steps _ _
    exact le_rfl
  have h := countM_spec cs
  simp only [acceleratedM,Meter.next,acceleratedCost]
  cases e : (attemptM cs).out with
  | none => exact ⟨h.1,by simpa only [Option.isSome_none,Bool.false_eq_true,if_false,h.2]
      using Nat.add_le_add_right (Nat.add_le_add_right a (countM cs).steps) 1⟩
  | some k => exact ⟨(attempt_spec cs k e).symm,Nat.add_le_add_right (Nat.add_le_add_right a 1) 1⟩

theorem accelerated_infinite : (acceleratedM cs).out = none ↔ ¬ FinitePoses cs := by
  rw [(accelerated_spec cs).1,count_none_iff]

assert_kernel_only attempt_spec
assert_kernel_only accelerated_spec
assert_kernel_only accelerated_infinite
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
