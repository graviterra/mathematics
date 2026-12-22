import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteScalarRigidity

/-! # A single majorant for difference quotients crossing a turning point -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V : ℝ → ℝ} {a b r E : ℝ}

theorem root_increment (A B : ℝ) :
    |√B - √A| * √|A| ≤ |B-A| := by
  rcases le_total 0 A with ha|ha
  · rw [abs_of_nonneg ha]
    rcases le_total 0 B with hb|hb
    · have eq : B-A = (√B - √A)*(√B+√A) := by
        rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hb,Real.sq_sqrt ha]
      rw [eq,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) (abs_nonneg _)
    · rw [sqrt_eq_zero_of_nonpos hb,zero_sub,abs_neg,abs_of_nonneg (sqrt_nonneg _),
        ← sq,sq_sqrt ha,abs_of_nonpos (sub_nonpos.mpr (hb.trans ha))]
      linarith
  · rw [sqrt_eq_zero_of_nonpos ha,sub_zero,abs_of_nonneg (sqrt_nonneg _),abs_of_nonpos ha]
    rcases le_total 0 B with hb|hb
    · rw [abs_of_nonneg (sub_nonneg.mpr (ha.trans hb))]
      nlinarith [sq_nonneg (√B - √(-A)),sq_sqrt hb,sq_sqrt (neg_nonneg.mpr ha)]
    · rw [sqrt_eq_zero_of_nonpos hb,zero_mul]
      exact abs_nonneg _

theorem slope_bound (x : ℝ) (hx : E ≠ x) (D : ℝ) (hd : D ≠ E) :
    ‖slope (fun t => √(2*(t-x))) E D‖ ≤ 2 * (√|2*(E-x)|)⁻¹ := by
  have pos : 0 < √|2*(E-x)| := sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr hx)))
  rw [slope_def_field,Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hd)),
    mul_right_comm,← div_eq_mul_inv,le_div_iff₀ pos]
  refine (root_increment _ _).trans ?_
  rw [show 2*(D-x)-2*(E-x) = 2*(D-E) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem root_deriv (x : ℝ) (hx : E ≠ x) :
    HasDerivAt (fun t => √(2*(t-x))) (√(2*(E-x)))⁻¹ E := by
  rcases lt_or_gt_of_ne hx with h|h
  · have neg : 2*(E-x) ≤ 0 := by linarith
    rw [sqrt_eq_zero_of_nonpos neg,inv_zero]
    refine (hasDerivAt_const E (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with t ht
    exact sqrt_eq_zero_of_nonpos (by linarith)
  · have pos : 0 < 2*(E-x) := by linarith
    convert (((hasDerivAt_id' E).sub_const x).const_mul 2).sqrt pos.ne' using 1
    field_simp

assert_kernel_only root_increment
assert_kernel_only slope_bound
assert_kernel_only root_deriv
end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
