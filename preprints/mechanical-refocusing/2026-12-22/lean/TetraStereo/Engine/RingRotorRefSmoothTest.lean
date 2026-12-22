import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionData

/-!
# Detecting quiet directions from two velocity derivatives of position

The first and third directional derivatives suffice. Taking the difference
between opposite kicks removes the even terms without assuming an odd force.
-/

set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics
open scoped Topology PositionCLM
open Endpoint Refocus

private theorem second_postcomp {E Y Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : E → Y}
    (B : Y →L[ℝ] Z) (hf : ContDiff ℝ 2 f) (u v : E) :
    fderiv ℝ (fderiv ℝ (B ∘ f)) 0 u v = B (fderiv ℝ (fderiv ℝ f) 0 u v) := by
  let C := ContinuousLinearMap.compL ℝ E Y Z B
  have hd : fderiv ℝ (B ∘ f) = C ∘ fderiv ℝ f := funext fun x =>
    (B.hasFDerivAt.comp x ((hf.differentiable (by decide)) x).hasFDerivAt).fderiv
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [hd, (C.hasFDerivAt.comp 0 ((h.differentiable one_ne_zero) 0).hasFDerivAt).fderiv]
  rfl

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Q : X × X → X} {d : X}

theorem odd_velocity_of_derivatives (hQ : ContDiff ℝ 3 Q)
    (h₁ : fderiv ℝ Q 0 (0,d) = 0)
    (h₃ : fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) 0 (0,d) (0,d) (0,d) = 0) :
    Tendsto (fun s : ℝ => (s^3)⁻¹ • (Q (0,s • d) - Q (0,(-s) • d)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  have hB : ContDiff ℝ 2 (velocityDerivative Q) := hD.clm_comp contDiff_const
  have h₂ : fderiv ℝ (fderiv ℝ (velocityDerivative Q)) 0 (0,d) (0,d) d = 0 := by
    let V := (ContinuousLinearMap.compL ℝ X (X × X) X).flip (ContinuousLinearMap.inr ℝ X X)
    exact (DFunLike.congr_fun (second_postcomp V hD (0,d) (0,d)) d).trans h₃
  have dr (u : X) (s : ℝ) :
      HasDerivAt (fun t : ℝ => Q (0,t • u)) (velocityDerivative Q (0,s • u) u) s := by
    have hv : HasDerivAt (fun t : ℝ => (0,t • u)) ((0:X),u) s := by
      simpa only [Prod.smul_mk, smul_zero, one_smul] using
        (hasDerivAt_id' s).smul_const ((0:X),u)
    exact ((hQ.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt s hv
  let F (s : ℝ) := Q (0,s • d) - Q (0,(-s) • d)
  let D (s : ℝ) := velocityDerivative Q (0,s • d) d + velocityDerivative Q (0,(-s) • d) d
  have dF (s : ℝ) : HasDerivAt F (D s) s := by
    simpa only [F, D, smul_neg, neg_smul, map_neg, sub_neg_eq_add] using
      (dr d s).sub (dr (-d) s)
  have h := convex_univ.isLittleO_pow_succ_real (f := F) (f' := D) (n := 2)
    (mem_univ (0:ℝ)) (fun s _ => (dF s).hasDerivWithinAt)
    (by simpa only [nhdsWithin_univ, sub_zero] using
      symmetric_velocity_remainder hB (u := d) h₁ h₂)
  have hF : F 0 = 0 := by simp [F]
  have hl : F =o[𝓝 0] fun s => s^3 := by
    simpa only [nhdsWithin_univ, hF, sub_zero] using h
  exact (hl.mono nhdsWithin_le_nhds).tendsto_inv_smul_nhds_zero

variable [FiniteDimensional ℝ X] {F : X → X} {U : X → ℝ} {L : Set ℝ}
    {P A T : X →L[ℝ] X} {N : ℝ → X → X}

theorem Cubic.quiet_derivatives (c : Cubic F P A T N) (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ)
    (hd : ∀ t ∈ L, let Q := posMap r.complete |t|
      fderiv ℝ Q 0 (0,d) = 0 ∧ fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) 0 (0,d) (0,d) (0,d) = 0) :
    d ∈ quiet A T L := by
  obtain ⟨w,u,hw,hu,mw⟩ := linear_response P d
  obtain ⟨q,v,hq,hv,mq⟩ := linear_response A d
  refine ⟨q,v,hq,hv,mq,fun t ht => ?_⟩
  obtain ⟨h₁,h₃⟩ := hd t ht
  have ho := odd_velocity_of_derivatives (posMap_analytic r.complete af |t|).contDiff h₁ h₃
  have hb : velocityDerivative (fun z => (r.complete.atTime |t| z).1) 0 d = 0 := h₁
  rw [velocity_observe r.complete r.regular] at hb
  rw [← hu] at hb ho
  have hs := c.block_silent r.complete af r.work (abs_nonneg t) mw hw hb ho
  exact c.undetected mw hw mq hq (hv.trans hu.symm) (abs_nonneg t) hs.1 hs.2

assert_kernel_only odd_velocity_of_derivatives
assert_kernel_only Cubic.quiet_derivatives

end TetraStereo.Engine.RingSaddle.Passage
end
