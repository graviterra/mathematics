import TetraStereo.Combinatorics.LossReroute

/-! # Why visible bits alone do not suffice for signed transport

A two-bit shear fixes the first visible bit but changes its negative
reading. The failure occurs in the metric itself. Testing against parity
gives cross moment −1 before the change and 0 afterwards.
-/
namespace Graviterra.LossGrid
open GridMetric SignedSelection RankForcing RankForcing.Table SignedOrbit
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S) (u : Bool ↪ ℕ)
local notation "E" => realized S

private theorem shear_preserves_negative :
    wire h (Shear.move u false) (u false) false = wire h 1 (u false) false := by
  have off (x : World) (j : ℕ) (hj : j ≠ u false) :
      (Shear.move u false).val x j = x j := by
    by_cases a : j = u true
    · subst j
      rw [Shear.move,lifted_at]
      rfl
    exact lifted_out _ _ _ (by rintro (_|_) <;> exact Ne.symm (by assumption))
  have e : rename (Shear.move u false) (mark (u false) false 0) = mark (u false) false 0 := by
    refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
    change (∀ j, j ≠ u false → (Shear.move u false).val x j =
      (Shear.move u false).val y j) ↔ ∀ j, j ≠ u false → x j = y j
    exact ⟨fun d j hj => by simpa only [off x j hj,off y j hj] using d j hj,
      fun d j hj => by rw [off x j hj,off y j hj]; exact d j hj⟩
  rw [wire,wire,rename_one,Equiv.Perm.one_apply,e]

theorem shear_test :
    let V := wire h (Shear.move u true) (u true) true
    let X := wire h 1 (u false) false
    cross (E) X V = -1 ∧ cross (E) (relabel h (Shear.move u true) X) V = 0 := by
  dsimp only
  constructor
  · have w := wire_cross h (Shear.move u false) (u false) false true
    rw [shear_preserves_negative] at w
    unfold wire at w ⊢
    rw [Shear.parity] at w
    exact w
  have b : wire h (Shear.move u true) (u true) true =
      relabel h (Shear.move u true) (wire h 1 (u true) true) := by rw [wire_relabel,mul_one]
  have ne : u true ≠ u false := u.injective.ne (by decide)
  rw [b,relabel_cross]
  simpa only [wire,rename_one,Equiv.Perm.one_apply] using
    spare_cross h (s := {u false}) (j := u true) (by simp [ne])
      (mark_supported (by simp) false 0) true

theorem visible_insufficient :
    (∀ x, (Shear.move u true).val x (u false) = x (u false)) ∧
      relabel h (Shear.move u true) (wire h 1 (u false) false) ≠ wire h 1 (u false) false := by
  refine ⟨fun x => Shear.off u x (u.injective.ne (by decide)),fun e => ?_⟩
  obtain ⟨a,b⟩ := shear_test h u
  rw [e,a] at b
  norm_num at b

#print axioms shear_test
#print axioms visible_insufficient
end
end Graviterra.LossGrid
