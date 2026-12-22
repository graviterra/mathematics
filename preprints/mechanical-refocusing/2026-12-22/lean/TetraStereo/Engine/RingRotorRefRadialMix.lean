import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadialTube

/-!
Differentiating a change of force at a variable switching time.
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff PositionCLM
open Endpoint Refocus

namespace Radial

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t s : ℝ} {hc : Complete F} {hg : Complete G}
  {x z : X} {y v : X × X} {m : ℕ} {A T : X →L[ℝ] X} {D : ℝ → X → X}


omit [FiniteDimensional ℝ X] in
theorem deriv_scale {M : ℝ → X × X} {J : X × X → X × X →L[ℝ] X}
    (dJ : Differentiable ℝ J) (dM : HasDerivAt M v 0)
    (hd : ContDiff ℝ 1 (Function.uncurry D)) (hx : (M 0).1 = s • x)
    (hs : s ≠ 0) (z : X) (m : ℕ) :
    HasDerivAt (fun a => -(s^(m+1)) * ⟪z,J (M a) (0,D s (s⁻¹ • (M a).1))⟫_ℝ)
      (-(s^m) * ⟪z,s • fderiv ℝ J (M 0) v (0,D s x) +
        J (M 0) (0,fderiv ℝ (D s) x v.1)⟫_ℝ) 0 := by
  have p : HasDerivAt (fun a => (M a).1) v.1 0 := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt 0 dM
  have k := ((Position.scaled_differentiable hd s _).hasFDerivAt.comp_hasDerivAt 0
    (p.const_smul s⁻¹))
  have j : HasDerivAt (fun a => J (M a)) (fderiv ℝ J (M 0) v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := J) (l' := fderiv ℝ J (M 0)) (0:ℝ)
      (dJ (M 0)).hasFDerivAt dM
  have b := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt 0
    (j.clm_apply ((hasDerivAt_const (0:ℝ) (0:X)).prodMk k))
  convert b.const_mul (-(s^(m+1))) using 1
  simp only [Function.comp_def,innerSL_apply_apply,Pi.smul_apply,hx,inv_smul_smul₀ hs,
    map_smul,inner_add_right,real_inner_smul_right]
  rw [show ((0:X),s⁻¹ • fderiv ℝ (D s) x v.1) = s⁻¹ • ((0:X),fderiv ℝ (D s) x v.1)
    by simp [Prod.smul_mk],map_smul,real_inner_smul_right]
  field_simp
  ring

theorem switched (r : Split F U A T) (hg : Complete G) (af : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0) (hz : z ∈ (quiet A T L)ᗮ)
    (he : ∀ s x, F (s • x) - G (s • x) - s^(m+1) • D s x ∈ quiet A T L)
    (hs : s ≠ 0) (y : X × X) (t : ℝ) :
    HasDerivAt (fun u => ⟪z,posMap r.complete (|h|-u) (hg.atTime u y)⟫_ℝ)
      (-(s^(m+1)) * ⟪z,fderiv ℝ (posMap r.complete (|h|-t)) (hg.atTime t y)
        (0,D s (s⁻¹ • (hg.atTime t y).1))⟫_ℝ) t := by
  let a := hg.atTime t y
  let J := fderiv ℝ (posMap r.complete (|h|-t)) a
  let d := D s (s⁻¹ • a.1)
  have e := he s (s⁻¹ • a.1)
  rw [smul_inv_smul₀ hs] at e
  have b := quiet_vertical r af hl hn hz e a (|h|-t)
  change ⟪z,J (0,F a.1-G a.1-s^(m+1) • d)⟫_ℝ = 0 at b
  rw [show ((0:X),F a.1-G a.1-s^(m+1) • d) =
    -((0:X),G a.1-F a.1) - s^(m+1) • ((0:X),d)
    by simp [Prod.mk_sub_mk,Prod.smul_mk,Prod.neg_mk],
    map_sub,map_neg,map_smul,inner_sub_right,inner_neg_right,real_inner_smul_right] at b
  convert (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt t
    (switch_deriv r.complete hg af y |h| t) using 1
  change -(s^(m+1)) * ⟪z,J (0,d)⟫_ℝ = ⟪z,J (0,G a.1-F a.1)⟫_ℝ
  linarith

def blend (hc : Complete F) (hg : Complete G) (h : ℝ) (z : X)
    (y v : X × X) (p : ℝ × ℝ) : ℝ :=
  ⟪z,posMap hc (h-p.1) (hg.atTime p.1 (y+p.2 • v))⟫_ℝ

theorem blend_smooth (hc : Complete F) (hg : Complete G) (af : AnalyticOnNhd ℝ F univ)
    (ag : AnalyticOnNhd ℝ G univ) (h : ℝ) (z : X) (y v : X × X) :
    ContDiff ℝ 2 (blend hc hg h z y v) := by
  have g := (smooth_joint hg ag).comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1,y+p.2 • v)) by fun_prop)
  exact ((innerSL ℝ z).contDiff.comp (((smooth_joint hc af).comp
    (((contDiff_const (c := h)).sub contDiff_fst).prodMk g)).fst)).of_le (by decide)

theorem blend_deriv (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) (g0 : G 0 = 0)
    (hl : h ∈ L) (hn : h ≠ 0) (hz : z ∈ (quiet A T L)ᗮ)
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) - s^(m+1) • D s x ∈ quiet A T L)
    (hs : s ≠ 0) (x : X) (v : X × X) (t : ℝ) :
    HasDerivAt (fun u => deriv (fun a => blend r.complete hg |h| z (s • x,0) v (u,a)) 0)
      (-(s^m) * integrand r.complete hg D |h| z x v s t) t := by
  refine interchange (blend_smooth r.complete hg af ag |h| z (s • x,0) v)
    (fun a => switched r hg af hl hn hz he hs ((s • x,0)+a • v) t) ?_
  let M := fun a : ℝ => hg.atTime t ((s • x,0)+a • v)
  have b : HasDerivAt (fun a : ℝ => ((s • x,0)+a • v)) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (s • x,0)
  have c : HasDerivAt M (fderiv ℝ (hg.atTime t) (s • x,0) v) 0 := by
    simpa only [zero_smul,add_zero] using
      ((hg.analytic_atTime ag t _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 b)
  have j := (contDiff_infty_iff_fderiv.mp
    (show ContDiff ℝ ∞ (posMap r.complete (|h|-t)) from (posMap_analytic _ af _).contDiff)).2
  have q : (M 0).1 = s • ray hg x s t := by
    simp only [M,zero_smul,add_zero]
    exact ray_exact hg ag g0 x s t
  have d := deriv_scale (j.differentiable (by decide)) c hd q hs z m
  simp only [M,zero_smul,add_zero] at d
  exact d

assert_kernel_only deriv_scale
assert_kernel_only switched
assert_kernel_only blend_smooth
assert_kernel_only blend_deriv

end Radial

end TetraStereo.Engine.RingSaddle.Passage
end
