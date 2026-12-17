import TetraStereo.Combinatorics.UniversalMolJointChordFiber
import TetraStereo.Combinatorics.UniversalMolLensQuickRoot

/-!
# Decide which rational branches to explore

A negative radicand refutes the input. A nonnegative rational square
gives one or two distinct rational pins. In the nonsquare case this
pass declines to branch. That case does not imply infeasibility.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

inductive Action where
  | skip
  | reject
  | fix (q : ℚ)
  | fork (q r : ℚ)
  deriving DecidableEq, Repr

def Action.Says (d : ℝ) : Action → Prop
  | .skip => True
  | .reject => False
  | .fix q => d = q
  | .fork q r => q ≠ r ∧ (d = q ∨ d = r)

def choose (e : Equation) (x : Option ℚ) : Action :=
  if e.rad < 0 then .reject else
  match x with
  | none => .skip
  | some t => if t = 0 then .fix e.mid else .fork (e.mid-t) (e.mid+t)

def act : Fiber → Meter Action
  | .empty => unitOp .reject
  | .any => unitOp .skip
  | .one q => unitOp (.fix q)
  | .curve e => (Lens.exactRootM e.rad).localOp (choose e)

def actCost : Fiber → ℕ
  | .curve e => Lens.rootCost e.rad + 1
  | _ => 1

theorem act_steps (s : Fiber) : (act s).steps ≤ actCost s := by
  cases s with
  | curve e => exact Nat.add_le_add_right (Lens.exactRootM_steps _) 1
  | _ => exact le_rfl

theorem act_sound {s : Fiber} {d : ℝ} (h : Fiber.Allows d s) :
    Action.Says d (act s).out := by
  cases s with
  | empty => exact h.elim
  | one q => exact h
  | any => trivial
  | curve e =>
    change (d - (e.mid:ℝ))^2 = (e.rad:ℝ) at h
    have pos : 0 ≤ (e.rad:ℝ) := h ▸ sq_nonneg _
    have hn : ¬ e.rad < 0 := not_lt.mpr (by exact_mod_cast pos)
    simp only [act,Meter.localOp,choose,if_neg hn]
    cases hit : (Lens.exactRootM e.rad).out with
    | none => trivial
    | some t =>
      have p := Lens.exactRootM_sound e.rad t hit
      rw [← p,Rat.cast_pow] at h
      by_cases z : t = 0
      · simp only [z,if_true,Action.Says]
        subst t
        simp [sub_eq_zero] at h
        exact h
      simp only [if_neg z,Action.Says]
      refine ⟨fun eq => z (by linarith),?_⟩
      push_cast
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with u|u
      · exact Or.inr (by linarith)
      exact Or.inl (by linarith)

theorem curve_skip_iff (e : Equation) :
    (act (.curve e)).out = .skip ↔ 0 ≤ e.rad ∧ ¬ ∃ t : ℚ, e.rad = t^2 := by
  by_cases h : e.rad < 0
  · simp [act,Meter.localOp,choose,h,not_le.mpr h]
  simp only [act,Meter.localOp,choose,if_neg h,and_iff_right (le_of_not_gt h)]
  cases hit : (Lens.exactRootM e.rad).out with
  | none =>
    refine iff_of_true rfl ?_
    rintro ⟨t,eq⟩
    rw [eq,Lens.exactRootM_complete] at hit
    contradiction
  | some t =>
    have p := Lens.exactRootM_sound e.rad t hit
    apply iff_of_false _ (fun no => no ⟨t,p.symm⟩)
    by_cases z : t = 0 <;> simp [z]

assert_kernel_only act_steps
assert_kernel_only act_sound
assert_kernel_only curve_skip_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
