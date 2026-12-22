import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeWeight

/-!
# One direction of the weighted divergence identity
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

theorem tail_direction (c : Continuous w) (hb : ∀ t, b ≤ t → w t = 0)
    (d : ContDiff ℝ 1 G) (v : X) :
    (∫ x, tail w b (‖x‖^2) * ⟪v,fderiv ℝ G x v⟫_ℝ) =
    ∫ x, 2 * w (‖x‖^2) * (⟪x,v⟫_ℝ * ⟪v,G x⟫_ℝ) := by
  let f := fun z : X => tail w b (‖z‖^2)
  let g := (innerSL ℝ v) ∘ G
  have df : Differentiable ℝ f :=
    fun x => ((tail_deriv c b _).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).differentiableAt
  have dg : Differentiable ℝ g :=
    (innerSL ℝ v).differentiable.comp (d.differentiable one_ne_zero)
  have dr (x : X) : fderiv ℝ g x v = ⟪v,fderiv ℝ G x v⟫_ℝ := by
    rw [show g = (innerSL ℝ v) ∘ G from rfl,
      ((innerSL ℝ v).hasFDerivAt.comp x (d.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl
  have dl (x : X) : fderiv ℝ f x v = -2 * w (‖x‖^2) * ⟪x,v⟫_ℝ := tail_gradient c _ _ _
  have fc := df.continuous
  have gc := dg.continuous
  have dc := d.continuous_fderiv one_ne_zero
  have fi : Integrable (fun x => fderiv ℝ f x v * g x) := by
    simp_rw [dl]
    exact compact_radial (by fun_prop) b (fun x hx => by simp [hb _ hx])
  have gi : Integrable (fun x => f x * fderiv ℝ g x v) := by
    simp_rw [dr]
    exact compact_radial (by fun_prop) b (fun x hx => by simp [f,tail_zero hb hx])
  have hi : Integrable (fun x => f x * g x) :=
    compact_radial (fc.mul gc) b (fun x hx => by simp [f,tail_zero hb hx])
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable fi gi hi df dg
  simp_rw [dr,dl] at e
  rw [← integral_neg] at e
  refine e.trans (integral_congr_ae ?_)
  filter_upwards with x
  simp [g,mul_assoc]

assert_kernel_only tail_direction



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
