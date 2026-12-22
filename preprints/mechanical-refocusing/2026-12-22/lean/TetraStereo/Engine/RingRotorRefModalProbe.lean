import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPair

/-! # The undetectable quadratic response on a returning impulse -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

open Radial

theorem linear_tangent (P : X →L[ℝ] X) (m : Motion P q p) (t : ℝ) (y : X × X) :
    fderiv ℝ ((complete_linear P).atTime t) y (q 0,p 0) = (q t,p t) := by
  have hf : ContDiff ℝ 1 (fun x => P x) := P.contDiff
  have hv := (Census.linearization (complete_linear P) hf y).1
  let a := (q 0,p 0)
  let W := fun t => Census.jacobian (complete_linear P) y t a
  have hw : Motion P (fun t => (W t).1) (fun t => (W t).2) := by
    refine ⟨hv.velocity hf _,fun u => ?_⟩
    have he := hv.acceleration hf a u
    rw [P.hasFDerivAt.fderiv] at he
    exact he
  have h := hw.unique P.contDiff m (by simp [W,a,hv.start]) (by simp [W,a,hv.start]) t
  exact Prod.ext h.1 h.2

theorem probe (a : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (f0 : F 0 = 0) (df : fderiv ℝ F 0 = P) (hn : h ≠ 0)
    (m : Motion P q p) (q0 : q 0 = 0) (p0 : p 0 = x) (qh : q |h| = 0)
    {D : ℝ → X → X} (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s : ℝ, ∀ x, F (s • x)-P (s • x) = s^3 • D s x)
    (ht : Tendsto (fun s : ℝ => ⟪p |h|,(s^2)⁻¹ •
      fderiv ℝ (posMap a.complete |h|) (s • x,0) (0,x)⟫_ℝ) (𝓝[≠] 0) (𝓝 0)) :
    (∫ t in (0:ℝ)..|h|, -⟪q t,fderiv ℝ (D 0) (p t) (q t)⟫_ℝ) = 0 := by
  let b := complete_linear P
  have ag : AnalyticOnNhd ℝ (fun x => P x) univ := fun x _ => P.analyticAt x
  have ev (t : ℝ) (y : X × X) :
      fderiv ℝ (b.atTime t) y (0,x) = (q t,p t) := by
    simpa only [q0,p0] using linear_tangent P m t y
  have fx (t : ℝ) : ray b x 0 t = p t := by
    rw [ray_zero,projected b ag]
    simpa only [p0,q0,map_zero] using congrArg Prod.fst (linear_tangent P (shift m) t (0,0))
  let W := integrand a.complete b D |h| (p |h|) x (0,x)
  have ct : Continuous (fun s => ∫ t in (0:ℝ)..|h|, W s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := W) (integrand_cont a.complete b af ag hd |h| (p |h|) x (0,x)) 0 |h|
  have ez : (∫ t in (0:ℝ)..|h|, W 0 t) = 0 := by
    apply tendsto_nhds_unique (ct.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have e := integral_eq a b af ag (map_zero P) (mem_univ _) hn
      (perpendicular_univ (p |h|) A T) hd (m := 2) (by intro u y; rw [he,sub_self]; simp)
      (show s ≠ 0 from hs) x (0,x)
    have hq : fderiv ℝ (posMap b |h|) (s • x,0) (0,x) = 0 := by
      rw [projected b ag,ev,qh]
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,hq,sub_zero] at e
    exact e.symm
  refine Eq.trans (intervalIntegral.integral_congr (f := fun t =>
    -⟪q t,fderiv ℝ (D 0) (p t) (q t)⟫_ℝ) (g := W 0) ?_) ez
  intro t _
  simp only [W,integrand,zero_smul,zero_add,ev,fx,still b ag.contDiff (map_zero P)]
  exact (projected_return a.complete af a.work f0 df m q0 qh t _).symm

assert_kernel_only linear_tangent
assert_kernel_only probe
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
