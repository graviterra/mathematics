import TetraStereo.KernelOnly
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Transporting signs, including equality, through squared comparisons -/
namespace TetraStereo.Combinatorics.Gap
noncomputable section

structure Same (x y : ℝ) : Prop where
  nonneg : 0 ≤ x ↔ 0 ≤ y
  nonpos : x ≤ 0 ↔ y ≤ 0

namespace Same
variable {a a' b b' : ℝ}

theorem refl (x : ℝ) : Same x x := ⟨Iff.rfl,Iff.rfl⟩
theorem symm (ha : Same a a') : Same a' a :=
  ⟨ha.nonneg.symm,ha.nonpos.symm⟩

theorem pos (ha : Same a a') : 0 < a ↔ 0 < a' := by
  rw [← not_le,← not_le,ha.nonpos]

theorem negated (ha : Same a a') : Same (-a) (-a') :=
  ⟨by simpa using ha.nonpos,by simpa using ha.nonneg⟩

theorem both_pos (ha : 0 < a) (hb : 0 < b) : Same a b :=
  ⟨iff_of_true ha.le hb.le,iff_of_false ha.not_ge hb.not_ge⟩

theorem both_neg (ha : a < 0) (hb : b < 0) : Same a b :=
  ⟨iff_of_false ha.not_ge hb.not_ge,iff_of_true ha.le hb.le⟩

theorem root (ha : Same a a') : Same (√a) (√a') := by
  by_cases h : a ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos h,Real.sqrt_eq_zero_of_nonpos (ha.nonpos.mp h)]
    exact refl _
  exact both_pos (Real.sqrt_pos.mpr (lt_of_not_ge h))
    (Real.sqrt_pos.mpr (ha.pos.mp (lt_of_not_ge h)))

theorem mul (ha : Same a a') (hb : Same b b') : Same (a*b) (a'*b') := by
  constructor
  · simp only [mul_nonneg_iff,ha.nonneg,ha.nonpos,hb.nonneg,hb.nonpos]
  simp only [mul_nonpos_iff,ha.nonneg,ha.nonpos,hb.nonneg,hb.nonpos]

private theorem along (ha : 0 ≤ a) (hb : b ≤ 0) :
    0 ≤ a+b ↔ 0 ≤ a^2-b^2 := by
  constructor <;> intro h <;> nlinarith

private theorem sum_nonneg (ha : Same a a') (hb : Same b b')
    (hs : Same (a^2-b^2) (a'^2-b'^2)) : 0 ≤ a+b ↔ 0 ≤ a'+b' := by
  by_cases h : 0 ≤ a
  · by_cases k : 0 ≤ b
    · exact iff_of_true (add_nonneg h k) (add_nonneg (ha.nonneg.mp h) (hb.nonneg.mp k))
    rw [along h (le_of_not_ge k),along (ha.nonneg.mp h) (hb.nonpos.mp (le_of_not_ge k))]
    exact hs.nonneg
  by_cases k : 0 ≤ b
  · rw [add_comm,add_comm a',along k (le_of_not_ge h),
      along (hb.nonneg.mp k) (ha.nonpos.mp (le_of_not_ge h))]
    simpa only [neg_sub] using hs.negated.nonneg
  exact iff_of_false (add_neg (lt_of_not_ge h) (lt_of_not_ge k)).not_ge
    (add_neg (lt_of_not_ge (mt ha.nonneg.mpr h)) (lt_of_not_ge (mt hb.nonneg.mpr k))).not_ge

theorem add (ha : Same a a') (hb : Same b b')
    (hs : Same (a^2-b^2) (a'^2-b'^2)) : Same (a+b) (a'+b') := by
  refine ⟨sum_nonneg ha hb hs,?_⟩
  have e := sum_nonneg ha.negated hb.negated (by simpa only [neg_sq] using hs)
  simpa only [← neg_add,neg_nonneg] using e

/-- A nonnegative base and the three polynomial signs suffice. -/
theorem quadratic {w w' : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') (h : Same w w')
    (ha : Same a a') (hb : Same b b')
    (he : Same (a^2-b^2*w) (a'^2-b'^2*w')) :
    Same (a+b*√w) (a'+b'*√w') := by
  apply ha.add (hb.mul h.root)
  rwa [mul_pow,mul_pow,Real.sq_sqrt hw,Real.sq_sqrt hw']

end Same
assert_kernel_only Same.add
assert_kernel_only Same.quadratic
end
end TetraStereo.Combinatorics.Gap
