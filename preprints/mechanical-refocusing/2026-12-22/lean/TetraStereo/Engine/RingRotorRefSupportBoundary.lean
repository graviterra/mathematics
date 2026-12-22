import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportLift

/-!
# The first variation of the action is a boundary term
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
theorem boundary {hc : Complete F} {z : (X × X) × ℝ}
    {W : ℝ → ((X × X) × ℝ) →L[ℝ] ((X × X) × ℝ)}
    (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (m : Tangent (fun t => fderiv ℝ (field F V) (lift hc V z t)) W)
    (u : (X × X) × ℝ) (t : ℝ) :
    (W t u).2 - ⟪(hc.flow z.1 t).2,(W t u).1.1⟫_ℝ = u.2 - ⟪z.1.2,u.1.1⟫_ℝ := by
  have h (s : ℝ) : HasDerivAt
      (fun r => (W r u).2 - ⟪(hc.flow z.1 r).2,(W r u).1.1⟫_ℝ) 0 s := by
    have d := m.apply u s
    rw [linear hf hw] at d
    have b := (ContinuousLinearMap.snd ℝ (X × X) ℝ).hasFDerivAt.comp_hasDerivAt s d
    have c := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt s
      ((ContinuousLinearMap.fst ℝ (X × X) ℝ).hasFDerivAt.comp_hasDerivAt s d)
    convert b.sub (((hc.run z.1).velocity s).inner ℝ c) using 1
    simp only [lift,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
      real_inner_comm (W s u).1.2]
    ring
  simpa only [m.start,ContinuousLinearMap.id_apply,hc.start] using
    is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

assert_kernel_only boundary



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
