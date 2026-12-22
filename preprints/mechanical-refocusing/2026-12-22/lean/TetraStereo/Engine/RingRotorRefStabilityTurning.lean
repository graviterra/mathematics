import TetraStereo.KernelOnly
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TetraStereo.Engine.RingRotorRefStabilityRadicand

/-! # Uniform integrable majorant near both sides of a turning point -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V : ℝ → ℝ} {a b r E : ℝ}

theorem singular (ha : 0 < a) (hr : a ≤ r) :
    IntervalIntegrable (fun x : ℝ => (√|x-a|)⁻¹) volume 0 r := by
  have angle {x : ℝ} (h : 0 ≤ x) : x ^ (-(1/2:ℝ)) = (√x)⁻¹ := by
    rw [Real.rpow_neg h,Real.sqrt_eq_rpow]
  have left : IntervalIntegrable (fun x : ℝ => (a-x)^(-(1/2:ℝ))) volume 0 a := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := a) (b := 0)
      (by norm_num : (-1:ℝ) < -(1/2))).comp_sub_left a
  have right : IntervalIntegrable (fun x : ℝ => (x-a)^(-(1/2:ℝ))) volume a r := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r-a)
      (by norm_num : (-1:ℝ) < -(1/2))).comp_sub_right a
  refine IntervalIntegrable.trans (b := a) (left.congr ?_) (right.congr ?_)
  · intro x hx
    rw [uIoc_of_le ha.le] at hx
    dsimp only
    rw [angle (sub_nonneg.mpr hx.2),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2)]
  · intro x hx
    rw [uIoc_of_le hr] at hx
    dsimp only
    rw [angle (sub_nonneg.mpr hx.1.le),abs_of_nonneg (sub_nonneg.mpr hx.1.le)]

theorem bound_integrable (cv : Continuous V) (mono : StrictMonoOn V (Ici 0))
    (ha : 0 < a) (hr : a ≤ r) (eq : V a = E)
    (dv : HasDerivAt V b a) (hb : 0 < b) :
    IntervalIntegrable (fun x => (√|2*(E-V x)|)⁻¹) volume 0 r := by
  have cd : Continuous (dslope V a) := continuous_iff_continuousAt.mpr fun x => by
    by_cases h : x = a
    · subst x
      exact continuousAt_dslope_same.mpr dv.differentiableAt
    exact (continuousAt_dslope_of_ne h).mpr cv.continuousAt
  have pos : ∀ x ∈ uIcc 0 r, 0 < dslope V a x := by
    intro x hx
    rw [uIcc_of_le (ha.le.trans hr)] at hx
    by_cases h : x = a
    · rwa [h,dslope_same,dv.deriv]
    rw [dslope_of_ne _ h]
    exact mono.slope_pos ha.le hx.1 (Ne.symm h)
  have c : ContinuousOn (fun x => (√|2*dslope V a x|)⁻¹) (uIcc 0 r) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    exact (sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero (by norm_num) (pos x hx).ne'))).ne'
  apply ((singular ha hr).mul_continuousOn c).congr
  intro x _
  have e : E - V x = -((x-a)*dslope V a x) := by
    rw [← smul_eq_mul,sub_smul_dslope,eq,neg_sub]
  dsimp only
  rw [e,show 2 * -((x-a)*dslope V a x) = -((x-a)*(2*dslope V a x)) by ring,
    abs_neg,abs_mul (x-a),sqrt_mul (abs_nonneg (x-a)),mul_inv]

theorem quarter_integrable (cv : Continuous V) (mono : StrictMonoOn V (Ici 0))
    (ha : 0 < a) (eq : V a = E) (dv : HasDerivAt V b a) (hb : 0 < b) :
    IntervalIntegrable (fun x => (√(2*(E-V x)))⁻¹) volume 0 a := by
  apply (bound_integrable cv mono ha le_rfl eq dv hb).congr
  intro x hx
  rw [uIoc_of_le ha.le] at hx
  have h : V x ≤ E := (mono.monotoneOn hx.1.le ha.le hx.2).trans_eq eq
  dsimp only
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))]

assert_kernel_only singular
assert_kernel_only bound_integrable
assert_kernel_only quarter_integrable
end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
