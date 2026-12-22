import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeDirection

/-!
# Weighted divergence and the sign of radial flux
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

variable {w : ℝ → ℝ} {b : ℝ} {G : X → X}

theorem tail_divergence (c : Continuous w) (hb : ∀ t, b ≤ t → w t = 0)
    (d : ContDiff ℝ 1 G) :
    (∫ x, tail w b (‖x‖^2) * LinearMap.trace ℝ X (fderiv ℝ G x).toLinearMap) =
    ∫ x, 2 * w (‖x‖^2) * ⟪x,G x⟫_ℝ := by
  let B := stdOrthonormalBasis ℝ X
  have dc := d.continuous_fderiv one_ne_zero
  have gc := d.continuous
  have tc : Continuous (tail w b) :=
    continuous_iff_continuousAt.mpr (fun x => (tail_deriv c b x).continuousAt)
  have t (v : X) : Integrable (fun x => tail w b (‖x‖^2) * ⟪v,fderiv ℝ G x v⟫_ℝ) :=
    compact_radial (by fun_prop) b (fun x hx => by simp [tail_zero hb hx])
  have u (v : X) : Integrable (fun x => 2 * w (‖x‖^2) * (⟪x,v⟫_ℝ * ⟪v,G x⟫_ℝ)) :=
    compact_radial (by fun_prop) b (fun x hx => by simp [hb _ hx])
  have e (x : X) := B.sum_inner_mul_inner x (G x)
  simp_rw [LinearMap.trace_eq_sum_inner _ B,← e,Finset.mul_sum]
  have t' (v : X) :
      Integrable (fun x => tail w b (‖x‖^2) * ⟪v,(fderiv ℝ G x).toLinearMap v⟫_ℝ) := t v
  rw [integral_finset_sum _ (fun i _ => t' (B i)),integral_finset_sum _ (fun i _ => u (B i))]
  exact Finset.sum_congr rfl (fun i _ => tail_direction c hb d (B i))

theorem radial_test (c : Continuous w) (hb : ∀ t, b ≤ t → w t = 0) (hw : 0 ≤ w)
    (d : ContDiff ℝ 1 G) (tr : ∀ x, LinearMap.trace ℝ X (fderiv ℝ G x).toLinearMap ≤ 0) :
    (∫ x, 2 * w (‖x‖^2) * ⟪x,G x⟫_ℝ) ≤ 0 := by
  rw [← tail_divergence c hb d]
  exact integral_nonpos (fun x => mul_nonpos_of_nonneg_of_nonpos (tail_nonneg hb hw _) (tr x))

assert_kernel_only tail_divergence
assert_kernel_only radial_test



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
