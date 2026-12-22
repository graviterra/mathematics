import TetraStereo.KernelOnly
import Mathlib.Tactic.LinearCombination
import TetraStereo.Engine.RingRotorRefRouteScalar

/-! # Removing the Abel singularity by integrating over a symmetric interval -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V T A : ℝ → ℝ} {h r a b : ℝ}

theorem disk (ha : 0 ≤ a) :
    (∫ t in -√a..√a, √(2*(a-t^2))) = √2 * a * (π/2) := by
  have e := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1)
    (fun t : ℝ => √(2*(a-t^2))) (√a)
  rw [mul_neg_one,mul_one,smul_eq_mul] at e
  have k (x : ℝ) : √(2*(a-(√a*x)^2)) = (√2 * √a) * √(1-x^2) := by
    rw [mul_pow,sq_sqrt ha,show a-a*x^2 = a*(1-x^2) by ring,sqrt_mul (by norm_num),
      sqrt_mul ha,mul_assoc]
  rw [← e]
  simp_rw [k]
  rw [intervalIntegral.integral_const_mul,integral_sqrt_one_sub_sq]
  linear_combination (√2 * (π/2)) * sq_sqrt ha

theorem disk_extend (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫ t in -√b..√b, √(2*(a-t^2))) = √2 * a * (π/2) := by
  let f := fun t : ℝ => √(2*(a-t^2))
  have cf : Continuous f := by unfold f; fun_prop
  have le := sqrt_le_sqrt hb
  have z {c d : ℝ} (h : c ≤ d) (k : ∀ x ∈ Icc c d, a ≤ x^2) : (∫ t in c..d, f t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ : ℝ => (0:ℝ)) ?_).trans (by simp)
    intro x hx
    rw [uIcc_of_le h] at hx
    exact sqrt_eq_zero_of_nonpos (by linarith [k x hx])
  have zl := z (neg_le_neg le) (fun x hx => by nlinarith [hx.2,sqrt_nonneg a,sq_sqrt ha])
  have zr := z le (fun x hx => by nlinarith [hx.1,sqrt_nonneg a,sq_sqrt ha])
  change (∫ t in -√b..√b, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (-√b) (-√a))
    (cf.intervalIntegrable _ _),zl,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (-√a) (√a))
      (cf.intervalIntegrable _ _),zr,add_zero]
  exact disk ha

theorem swap (cv : Continuous V) (hr : 0 ≤ r) (b : ℝ) :
    (∫ t in -√b..√b, action V r (b-t^2)) =
      ∫ x in (0:ℝ)..r, ∫ t in -√b..√b, √(2*(b-t^2-V x)) := by
  let f := fun t x : ℝ => √(2*(b-t^2-V x))
  have c : Continuous (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  have e := (c.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := -√b) (b := √b)).prod (isCompact_Icc (a := 0) (b := r)))
    (μ := volume.prod volume)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn,← Measure.prod_restrict] at e
  unfold action
  simp_rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le
    (show -√b ≤ √b by linarith [sqrt_nonneg b])]
  exact integral_integral_swap e

assert_kernel_only disk
assert_kernel_only disk_extend
assert_kernel_only swap

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
