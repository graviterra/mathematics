import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadialMix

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


theorem line_value (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (h : ℝ) (z : X) (y v : X × X) :
    deriv (fun a : ℝ => ⟪z,posMap hc h (y+a • v)⟫_ℝ) 0 =
      ⟪z,fderiv ℝ (posMap hc h) y v⟫_ℝ := by
  have b : HasDerivAt (fun a : ℝ => y+a • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have c := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((posMap_analytic hc af h _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 b)
  simpa only [Function.comp_def,innerSL_apply_apply,zero_smul,add_zero] using c.deriv

theorem integral_eq (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) (g0 : G 0 = 0)
    (hl : h ∈ L) (hn : h ≠ 0) (hz : z ∈ (quiet A T L)ᗮ)
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) - s^(m+1) • D s x ∈ quiet A T L)
    (hs : s ≠ 0) (x : X) (v : X × X) :
    (∫ t in (0:ℝ)..|h|, integrand r.complete hg D |h| z x v s t) =
      ⟪z,((s^m)⁻¹ • (fderiv ℝ (posMap r.complete |h|) (s • x,0) -
        fderiv ℝ (posMap hg |h|) (s • x,0))) v⟫_ℝ := by
  have c : Continuous (fun t => -(s^m) * integrand r.complete hg D |h| z x v s t) :=
    continuous_const.mul ((integrand_cont r.complete hg af ag hd |h| z x v).comp
      (continuous_const.prodMk continuous_id'))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => blend_deriv r hg af ag g0 hl hn hz hd he hs x v t)
    (c.intervalIntegrable (0:ℝ) |h|)
  have b : (fun a => blend r.complete hg |h| z (s • x,0) v (|h|,a)) =
      fun a => ⟪z,posMap hg |h| ((s • x,0)+a • v)⟫_ℝ := by
    simp only [blend,sub_self,posMap,r.complete.at_zero,id_eq]
  have a : (fun a => blend r.complete hg |h| z (s • x,0) v (0,a)) =
      fun a => ⟪z,posMap r.complete |h| ((s • x,0)+a • v)⟫_ℝ := by
    simp only [blend,sub_zero,hg.at_zero,id_eq]
  rw [intervalIntegral.integral_const_mul,b,a,line_value hg ag,line_value r.complete af] at e
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,real_inner_smul_right,inner_sub_right]
  field_simp
  linarith

theorem integral_zero (r : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) (g0 : G 0 = 0)
    (hl : h ∈ L) (hn : h ≠ 0) (hz : z ∈ (quiet A T L)ᗮ)
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) - s^(m+1) • D s x ∈ quiet A T L)
    (hj : AtRest m (fderiv ℝ (posMap r.complete |h|)) (fderiv ℝ (posMap hg |h|)))
    (x : X) (v : X × X) :
    (∫ t in (0:ℝ)..|h|, integrand r.complete hg D |h| z x v 0 t) = 0 := by
  have c : Continuous (fun s => ∫ t in (0:ℝ)..|h|, integrand r.complete hg D |h| z x v s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := integrand r.complete hg D |h| z x v) (integrand_cont r.complete hg af ag hd |h| z x v) 0 |h|
  have f := (contDiff_infty_iff_fderiv.mp
    (show ContDiff ℝ ∞ (posMap r.complete |h|) from (posMap_analytic _ af _).contDiff)).2
  have g := (contDiff_infty_iff_fderiv.mp
    (show ContDiff ℝ ∞ (posMap hg |h|) from (posMap_analytic _ ag _).contDiff)).2
  have lim := hj.ray f g x
  have lin : Continuous (fun J : X × X →L[ℝ] X => ⟪z,J v⟫_ℝ) :=
    continuous_const.inner (continuous_id'.clm_apply continuous_const)
  have a := (lin.tendsto 0).comp lim
  simp only [ContinuousLinearMap.zero_apply,inner_zero_right] at a
  apply tendsto_nhds_unique (c.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (integral_eq r hg af ag g0 hl hn hz hd he (show s ≠ 0 from hs) x v).symm

assert_kernel_only line_value
assert_kernel_only integral_eq
assert_kernel_only integral_zero

end Radial

end TetraStereo.Engine.RingSaddle.Passage
end
