import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportLagrangian

/-!
# The first variation of the augmented flow
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter Census
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F : X → X} {V : X → ℝ} {τ : ℝ}

omit [FiniteDimensional ℝ X] in
theorem linear (hf : ContDiff ℝ 1 F) (hw : Work F V) (z w : (X × X) × ℝ) :
    fderiv ℝ (field F V) z w =
      ((w.1.2,fderiv ℝ F z.1.1 w.1.1),⟪w.1.2,z.1.2⟫_ℝ + ⟪F z.1.1,w.1.1⟫_ℝ) := by
  have a : ContDiff ℝ 1 (Flight.field F) := by unfold Flight.field; fun_prop
  have b := ((a.differentiable one_ne_zero z.1).hasFDerivAt.comp z hasFDerivAt_fst)
  have c := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z.1)).norm_sq.mul_const ((2:ℝ)⁻¹)).sub
    ((hw z.1.1).comp z.1 hasFDerivAt_fst)
  have d := b.prodMk (c.comp z hasFDerivAt_fst)
  have e : field F V = fun x => (Flight.field F x.1,‖x.1.2‖^2 * (2:ℝ)⁻¹ - V x.1.1) :=
    funext fun _ => by simp [field,lag,kinetic,div_eq_mul_inv]
  simp only [Function.comp_apply,Pi.sub_apply] at d
  rw [e,d.fderiv]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',linear_field hf,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,nsmul_eq_mul,smul_eq_mul,
    innerSL_apply_apply,inner_neg_left,real_inner_comm (w.1.2)]
  congr 1
  ring

variable {hc : Complete F} {z : (X × X) × ℝ}
  {W : ℝ → ((X × X) × ℝ) →L[ℝ] ((X × X) × ℝ)}

theorem tangent (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V) (z : (X × X) × ℝ) :
    ∃ W, Tangent (fun t => fderiv ℝ (field F V) (lift hc V z t)) W ∧
      ∀ t, HasFDerivAt (fun y => lift hc V y t) (W t) z := by
  have da := field_smooth hf hw
  have c : Continuous (lift hc V z) :=
    continuous_iff_continuousAt.mpr (fun t => (lift_run hc hf hw z t).continuousAt)
  have a := (da.continuous_fderiv one_ne_zero).comp c
  obtain ⟨W,m⟩ := operator_variation a
  refine ⟨W,m,fun t => ?_⟩
  exact (m.derivative (lift_cont hc hf hw) (lift_start hc V) (lift_run hc hf hw) a
    (fun _ => da.hasStrictFDerivAt one_ne_zero) t).hasFDerivAt

assert_kernel_only linear
assert_kernel_only tangent



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
