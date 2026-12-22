import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A comparison inequality for two zero endpoints

A centered tangent multiplier is regular throughout the interval
whenever its length times the frequency is strictly below π.
Completing a square gives a nonnegative derivative. Equality of the
endpoint values then forces the initial velocity to vanish.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Real
open scoped InnerProductSpace

def weight (k h t : ℝ) := -k * tan (k * (t-h/2))

theorem weight_derivative {k h t : ℝ} (hk : 0 ≤ k) (hh : k*|h| < π)
    (ht : t ∈ uIcc 0 h) :
    HasDerivAt (weight k h) (-(k^2) - (weight k h t)^2) t := by
  have hb : |t-h/2| ≤ |h|/2 := by
    rcases mem_uIcc.mp ht with ⟨ht,ht'⟩ | ⟨ht,ht'⟩
    · rw [abs_of_nonneg (ht.trans ht')]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [abs_of_nonpos (ht.trans ht')]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : |k * (t-h/2)| < π/2 := by
    rw [abs_mul,abs_of_nonneg hk]
    linarith only [mul_le_mul_of_nonneg_left hb hk,hh]
  have hc := (cos_pos_of_mem_Ioo (abs_lt.mp hl)).ne'
  have hd := (Real.hasDerivAt_tan hc).comp t
    (((hasDerivAt_id' t).sub_const (h/2)).const_mul k)
  convert hd.const_mul (-k) using 1
  rw [one_div,← Real.inv_one_add_tan_sq hc,inv_inv]
  unfold weight
  ring

theorem stopped {f d : ℝ → ℝ} {h : ℝ} (hh : h ≠ 0)
    (hd : ∀ t ∈ uIcc 0 h, HasDerivAt f (d t) t)
    (hp : ∀ t ∈ uIcc 0 h, 0 ≤ d t) (he : f 0 = f h) : d 0 = 0 := by
  have hm : MonotoneOn f (uIcc 0 h) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hp t (interior_subset ht))
  have hs (t : ℝ) (ht : t ∈ uIcc 0 h) : f t = f 0 := by
    rcases mem_uIcc.mp ht with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact le_antisymm ((hm ht right_mem_uIcc hb).trans he.ge) (hm left_mem_uIcc ht ha)
    · exact le_antisymm (hm ht left_mem_uIcc hb) (he.le.trans (hm right_mem_uIcc ht ha))
  have hu : UniqueDiffOn ℝ (uIcc 0 h) := by
    rcases lt_or_gt_of_ne hh with hlt|hgt
    · rw [uIcc_of_ge hlt.le]
      exact uniqueDiffOn_Icc hlt
    · rw [uIcc_of_le hgt.le]
      exact uniqueDiffOn_Icc hgt
  have hz : HasDerivWithinAt f 0 (uIcc 0 h) 0 :=
    (hasDerivWithinAt_const _ _ (f 0)).congr_of_mem hs left_mem_uIcc
  exact ((hd 0 left_mem_uIcc).hasDerivWithinAt.derivWithin
    (hu _ left_mem_uIcc)).symm.trans (hz.derivWithin (hu _ left_mem_uIcc))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem square_estimate {x y a : X} {k : ℝ} (b : ℝ)
    (ha : -(k^2) * ‖x‖^2 ≤ ⟪x,a⟫_ℝ) :
    0 ≤ ⟪x,a⟫_ℝ + ⟪y,y⟫_ℝ -
      ((-(k^2)-b^2) * ⟪x,x⟫_ℝ + b * (⟪x,y⟫_ℝ + ⟪y,x⟫_ℝ)) := by
  have h := real_inner_self_nonneg (x := y - b • x)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at h
  rw [← real_inner_self_eq_norm_sq] at ha
  linarith only [ha,h]

theorem zero_velocity {x y a : ℝ → X} {k h : ℝ}
    (hx : ∀ t ∈ uIcc 0 h, HasDerivAt x (y t) t)
    (hy : ∀ t ∈ uIcc 0 h, HasDerivAt y (a t) t)
    (ha : ∀ t ∈ uIcc 0 h, -(k^2)*‖x t‖^2 ≤ ⟪x t,a t⟫_ℝ)
    (hk : 0 ≤ k) (hh : k*|h| < π) (hn : h ≠ 0)
    (h₀ : x 0 = 0) (h₁ : x h = 0) : y 0 = 0 := by
  let f := fun t => ⟪x t,y t⟫_ℝ - weight k h t * ⟪x t,x t⟫_ℝ
  let d := fun t => ⟪x t,a t⟫_ℝ + ⟪y t,y t⟫_ℝ -
    ((-(k^2)-(weight k h t)^2) * ⟪x t,x t⟫_ℝ +
      weight k h t * (⟪x t,y t⟫_ℝ + ⟪y t,x t⟫_ℝ))
  have hd (t : ℝ) (ht : t ∈ uIcc 0 h) : HasDerivAt f (d t) t :=
    ((hx t ht).inner ℝ (hy t ht)).sub
      ((weight_derivative hk hh ht).mul ((hx t ht).inner ℝ (hx t ht)))
  have hp (t : ℝ) (ht : t ∈ uIcc 0 h) : 0 ≤ d t := square_estimate _ (ha t ht)
  have he := stopped hn hd hp (by simp [f,h₀,h₁])
  simpa [d,h₀] using he

assert_kernel_only weight_derivative
assert_kernel_only stopped
assert_kernel_only square_estimate
assert_kernel_only zero_velocity

end TetraStereo.Engine.RingSaddle.Passage.Census
end
