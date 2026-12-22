import TetraStereo.KernelOnly
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Volterra integral on the unit interval

Rescale the trajectory to unit duration, keeping the signed flight time
as a parameter. The integration operator is bounded in the path norm.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.AnalyticFlow

open Set
open scoped unitInterval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def primitive : C(I,E) →ₗ[ℝ] C(I,E) where
  toFun g := ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), IccExtend zero_le_one g s,
    (intervalIntegral.differentiable_integral_of_continuous (a := 0)
      (g.continuous.Icc_extend' (h := zero_le_one))).continuous.comp continuous_subtype_val⟩
  map_add' g k := ContinuousMap.ext fun t =>
    intervalIntegral.integral_add
      ((g.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable 0 (t:ℝ))
      ((k.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable 0 (t:ℝ))
  map_smul' c g := ContinuousMap.ext fun t =>
    intervalIntegral.integral_smul (a := 0) (b := (t:ℝ)) c (IccExtend zero_le_one g)

theorem primitive_bound (g : C(I,E)) : ‖primitive g‖ ≤ 1 * ‖g‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖∫ s in (0:ℝ)..(t:ℝ), IccExtend zero_le_one g s‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖g‖) (fun s _ => g.norm_coe_le_norm _)).trans ?_
  rw [sub_zero, abs_of_nonneg t.2.1, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) t.2.2

def integrate : C(I,E) →L[ℝ] C(I,E) :=
  primitive.mkContinuous 1 primitive_bound

/-- The integral equation in path space, valid also at zero and negative durations. -/
theorem integral_equation (f : C(E,E)) (p : ℝ → E)
    (hp : ∀ t, HasDerivAt p (f (p t)) t)
    (b : ℝ) (γ : C(I,E)) (hg : ∀ s : I, γ s = p (b*s)) :
    γ = ContinuousMap.const I (p 0) + b • integrate (f.comp γ) := by
  have h (s : ℝ) : HasDerivAt (fun t : ℝ => p (b*t)) (b • f (p (b*s))) s :=
    (hp _).scomp s (show HasDerivAt (fun t : ℝ => b*t) b s by
      simpa using (hasDerivAt_id' s).const_mul b)
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have hi : Continuous (fun s : ℝ => b • f (p (b*s))) :=
    (f.continuous.comp (hc.comp (continuous_const.mul continuous_id))).const_smul _
  apply ContinuousMap.ext
  intro t
  change γ t = p 0 + b • ∫ s in (0:ℝ)..(t:ℝ), IccExtend zero_le_one (f.comp γ) s
  rw [hg, ← intervalIntegral.integral_smul]
  have he : (∫ s in (0:ℝ)..(t:ℝ), b • IccExtend zero_le_one (f.comp γ) s) =
      ∫ s in (0:ℝ)..(t:ℝ), b • f (p (b*s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    dsimp only
    rw [IccExtend_of_mem _ _ (show s ∈ I from ⟨hs.1,hs.2.trans t.2.2⟩),
      ContinuousMap.comp_apply, hg]
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (hi.intervalIntegrable _ _), mul_zero, add_sub_cancel]

assert_kernel_only primitive_bound
assert_kernel_only integral_equation

end TetraStereo.Engine.RingSaddle.Passage.AnalyticFlow
end
