import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportBoundary

/-!
# The action vanishes on every antipodal orbit segment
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

theorem constant (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (he : hc.atTime τ = fun z => -z) (z : X × X) :
    action hc V z τ = action hc V 0 τ := by
  let b := fun s : ℝ => (s • z,(0:ℝ))
  let r := fun s => lift hc V (b s) τ
  have u (s : ℝ) : HasDerivAt b (z,0) s :=
    (show HasDerivAt (fun t : ℝ => t • z) z s by
      simpa using (hasDerivAt_id' s).smul_const z).prodMk (hasDerivAt_const _ _)
  have d (s : ℝ) : HasDerivAt (fun t => (r t).2) 0 s := by
    obtain ⟨W,m,f⟩ := tangent hc hf hw (b s)
    have l := (f τ).comp_hasDerivAt s (u s)
    have p : HasDerivAt (fun t => (r t).1) (W τ (z,0)).1 s :=
      (ContinuousLinearMap.fst ℝ (X × X) ℝ).hasFDerivAt.comp_hasDerivAt s l
    have q : HasDerivAt (fun t => (r t).2) (W τ (z,0)).2 s :=
      (ContinuousLinearMap.snd ℝ (X × X) ℝ).hasFDerivAt.comp_hasDerivAt s l
    have e : (W τ (z,0)).1 = -z := by
      have k : (fun t => (r t).1) = fun t => -(t • z) := funext fun t => congrFun he _
      rw [k] at p
      simpa using p.unique (((hasDerivAt_id' s).smul_const z).neg)
    have a := boundary hf hw m (z,0) τ
    rw [show hc.flow (b s).1 τ = -(b s).1 from congrFun he _,e] at a
    simp only [Prod.snd_neg,Prod.fst_neg,inner_neg_left,inner_neg_right,neg_neg] at a
    rwa [show (W τ (z,0)).2 = 0 by linarith] at q
  simpa only [r,b,lift,zero_add,zero_smul,one_smul] using
    is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) 1 0

theorem action_zero (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (z : X × X) :
    action hc V z τ = 0 := by
  have hz := Period.odd_force hc hf he 0
  rw [neg_zero] at hz
  haveI : IsAddTorsionFree X := .of_isTorsionFree ℝ _
  have h0 : F 0 = 0 := neg_eq_self.mp hz.symm
  rw [constant hc hf hw he]
  simp [action,hc.flow_zero hf h0,lag,kinetic,v0]

assert_kernel_only constant
assert_kernel_only action_zero



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
