import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityTurning

/-! # Differentiating the truncated action across the moving turning point -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V : ℝ → ℝ} {a b r E : ℝ}

theorem action_deriv (cv : Continuous V) (mono : StrictMonoOn V (Ici 0))
    (ha : 0 < a) (hr : a < r) (eq : V a = E) (dv : HasDerivAt V b a) (hb : 0 < b) :
    HasDerivAt (action V r) (∫ x in (0:ℝ)..a, (√(2*(E-V x)))⁻¹) E := by
  let F := fun (t x : ℝ) => √(2*(t-V x))
  let D := fun (t x : ℝ) => slope (fun y => F y x) E t
  have c (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have cd (t : ℝ) : Continuous (D t) := by
    simp only [D,slope_def_field]
    exact ((c t).sub (c E)).div_const _
  have ds (t : ℝ) : slope (action V r) E t = ∫ x in (0:ℝ)..r, D t x := by
    simp only [D,slope_def_field,intervalIntegral.integral_div]
    rw [intervalIntegral.integral_sub ((c t).intervalIntegrable _ _) ((c E).intervalIntegrable _ _)]
    rfl
  have ne (x : ℝ) (hx : x ≠ a) (h : x ∈ uIoc 0 r) : E ≠ V x := by
    rw [uIoc_of_le (ha.trans hr).le] at h
    rw [← eq]
    exact fun e => hx (mono.injOn h.1.le ha.le e.symm)
  have dct : Tendsto (fun t => ∫ x in (0:ℝ)..r, D t x) (𝓝[≠] E)
      (𝓝 (∫ x in (0:ℝ)..r, (√(2*(E-V x)))⁻¹)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => 2*(√|2*(E-V x)|)⁻¹)
      (Eventually.of_forall fun t => (cd t).aestronglyMeasurable) _
      ((bound_integrable cv mono ha hr.le eq dv hb).const_mul 2)
    · filter_upwards [Measure.ae_ne volume a] with x hx h
      exact hasDerivAt_iff_tendsto_slope.mp (root_deriv (V x) (ne _ hx h))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [Measure.ae_ne volume a] with x hx h
      exact slope_bound (V x) (ne _ hx h) t ht
  have zero : EqOn (fun _ : ℝ => (0:ℝ)) (fun x => (√(2*(E-V x)))⁻¹) (uIcc a r) := by
    intro x hx
    rw [uIcc_of_le hr.le] at hx
    have h : E ≤ V x := eq.symm.trans_le (mono.monotoneOn ha.le (ha.le.trans hx.1) hx.1)
    dsimp only
    rw [sqrt_eq_zero_of_nonpos (by linarith : 2*(E-V x) ≤ 0),inv_zero]
  have out : IntervalIntegrable (fun x => (√(2*(E-V x)))⁻¹) volume a r :=
    IntervalIntegrable.congr (zero.mono uIoc_subset_uIcc) intervalIntegrable_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (quarter_integrable cv mono ha eq dv hb) out,← intervalIntegral.integral_congr zero,
    intervalIntegral.integral_zero,add_zero] at dct
  rw [hasDerivAt_iff_tendsto_slope,funext ds]
  exact dct

assert_kernel_only action_deriv
end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
