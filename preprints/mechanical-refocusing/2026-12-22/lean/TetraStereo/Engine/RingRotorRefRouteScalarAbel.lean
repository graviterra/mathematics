import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteScalarDisk
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Abel inversion for a differentiable well via the action -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V T A : ℝ → ℝ} {h r a b : ℝ}

theorem action_integral (cv : Continuous V) (nonneg : ∀ x ≥ 0, 0 ≤ V x)
    (hr : 0 < r) (der : ∀ E ∈ Ioo 0 (V r), HasDerivAt (action V r) a E) :
    (∫ t in -√(V r)..√(V r), action V r (V r-t^2)) = (4/3)*a*(√(V r))^3 := by
  have ha := nonneg r hr.le
  have c : Continuous (fun t : ℝ => t^2) := by fun_prop
  have e : ∀ t ∈ uIcc (-√(V r)) (√(V r)), action V r (V r-t^2) = a*(V r-t^2) := by
    intro t ht
    rw [uIcc_of_le (by linarith [sqrt_nonneg (V r)])] at ht
    exact linear_action cv nonneg hr (by nlinarith [sq_sqrt ha,ht.1,ht.2])
      (by linarith [sq_nonneg t]) der
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (c.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_pow]
  norm_num
  linear_combination -2*a*√(V r)*sq_sqrt ha

theorem abel (cv : Continuous V) (v0 : V 0 = 0) (mono : MonotoneOn V (Ici 0))
    (hr : 0 < r) (der : ∀ E ∈ Ioo 0 (V r), HasDerivAt (action V r) a E) :
    (4/3)*a*(√(V r))^3 = (√2*(π/2)) * (r*V r - ∫ x in (0:ℝ)..r, V x) := by
  have nn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ V x := v0 ▸ mono self_mem_Ici hx hx
  rw [← action_integral cv nn hr der,swap cv hr.le]
  have e : ∀ x ∈ uIcc 0 r, (∫ t in -√(V r)..√(V r), √(2*(V r-t^2-V x))) =
      (√2*(π/2)) * (V r - V x) := by
    intro x hx
    rw [uIcc_of_le hr.le] at hx
    have k := disk_extend (sub_nonneg.mpr (mono hx.1 hr.le hx.2))
      (sub_le_self (V r) (nn x hx.1))
    simp_rw [sub_right_comm (V r) (_ ^ 2) (V x)]
    rw [k]
    ring
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (cv.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]

assert_kernel_only action_integral
assert_kernel_only abel

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
