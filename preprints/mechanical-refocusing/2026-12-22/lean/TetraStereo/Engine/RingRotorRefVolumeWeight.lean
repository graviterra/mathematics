import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumePolar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Radial tests for the divergence inequality
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

variable {w : ℝ → ℝ} {b : ℝ}

def tail (w : ℝ → ℝ) (b s : ℝ) := ∫ t in s..b, w t

theorem tail_zero (hb : ∀ t, b ≤ t → w t = 0) {s : ℝ} (hs : b ≤ s) :
    tail w b s = 0 := by
  unfold tail
  rw [intervalIntegral.integral_symm]
  have e : EqOn w (fun _ => (0:ℝ)) (uIcc b s) := by
    rw [uIcc_of_le hs]
    exact fun t ht => hb _ ht.1
  rw [intervalIntegral.integral_congr e]
  simp

theorem tail_nonneg (hb : ∀ t, b ≤ t → w t = 0) (hw : 0 ≤ w) (s : ℝ) :
    0 ≤ tail w b s := by
  rcases le_total s b with h|h
  · exact intervalIntegral.integral_nonneg_of_forall h hw
  exact (tail_zero hb h).ge

theorem tail_deriv (c : Continuous w) (b s : ℝ) :
    HasDerivAt (tail w b) (-w s) s :=
  intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem tail_gradient (c : Continuous w) (b : ℝ) (x y : X) :
    fderiv ℝ (fun z : X => tail w b (‖z‖^2)) x y = -2 * w (‖x‖^2) * ⟪x,y⟫_ℝ := by
  change fderiv ℝ (tail w b ∘ fun z : X => ‖z‖ ^ 2) x y = _
  rw [((tail_deriv c b _).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv]
  simp [two_smul]
  ring

theorem compact_radial {f : X → ℝ} (c : Continuous f) (b : ℝ)
    (h : ∀ x, b ≤ ‖x‖^2 → f x = 0) : Integrable f := by
  apply c.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (|b|+1))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have p : ‖x‖^2 < b := lt_of_not_ge (fun t => hx (h x t))
  nlinarith [le_abs_self b,sq_nonneg (‖x‖-1)]

assert_kernel_only tail
assert_kernel_only tail_zero
assert_kernel_only tail_nonneg
assert_kernel_only tail_deriv
assert_kernel_only tail_gradient
assert_kernel_only compact_radial



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
