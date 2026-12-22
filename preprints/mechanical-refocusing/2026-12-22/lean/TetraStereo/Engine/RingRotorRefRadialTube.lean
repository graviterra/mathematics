import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadialSwitch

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


theorem smooth_joint (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) :
    ContDiff ℝ ∞ (Function.uncurry hc.atTime) := (hc.analytic_flow af).contDiff

theorem smooth_jac (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) :
    ContDiff ℝ ∞ (fun p : ℝ × X × X => fderiv ℝ (hc.atTime p.1) p.2) := by
  have e : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × X × X => hc.atTime p.1)) :=
    (smooth_joint hc af).comp
      (show ContDiff ℝ ∞ (fun p : (ℝ × X × X) × X × X => (p.1.1,p.2)) by fun_prop)
  exact e.fderiv (show ContDiff ℝ ∞ (Prod.snd : ℝ × X × X → X × X) by fun_prop) (by simp)

theorem smooth_obs (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) :
    ContDiff ℝ ∞ (fun p : ℝ × X × X => fderiv ℝ (posMap hc p.1) p.2) := by
  have e : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × X × X => posMap hc p.1)) :=
    ((smooth_joint hc af).comp
      (show ContDiff ℝ ∞ (fun p : (ℝ × X × X) × X × X => (p.1.1,p.2)) by fun_prop)).fst
  exact e.fderiv (show ContDiff ℝ ∞ (Prod.snd : ℝ × X × X → X × X) by fun_prop) (by simp)

theorem smooth_second (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) :
    ContDiff ℝ ∞ (fun p : ℝ × X × X => fderiv ℝ (fderiv ℝ (posMap hc p.1)) p.2) := by
  have e : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × X × X => fderiv ℝ (posMap hc p.1))) :=
    (smooth_obs hc af).comp
      (show ContDiff ℝ ∞ (fun p : (ℝ × X × X) × X × X => (p.1.1,p.2)) by fun_prop)
  exact e.fderiv (show ContDiff ℝ ∞ (Prod.snd : ℝ × X × X → X × X) by fun_prop) (by simp)

/-- Smoothly divided rest trajectory on the reference ray. -/
def ray (hc : Complete F) (x : X) (s t : ℝ) : X :=
  ∫ a in (0:ℝ)..1, fderiv ℝ (posMap hc t) ((a*s) • x,0) (x,0)

theorem ray_cont (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (x : X) :
    Continuous (Function.uncurry (ray hc x)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : ℝ × ℝ => fun a => fderiv ℝ (posMap hc p.2) ((a*p.1) • x,0) (x,0))
  exact ((smooth_obs hc af).continuous.comp
    (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2,(p.2*p.1.1) • x,(0:X))) by fun_prop)).clm_apply
      continuous_const

theorem ray_zero (hc : Complete F) (x : X) (t : ℝ) :
    ray hc x 0 t = fderiv ℝ (posMap hc t) (0,0) (x,0) := by
  simp [ray,intervalIntegral.integral_const]

theorem ray_exact (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0)
    (x : X) (s t : ℝ) :
    posMap hc t (s • x,0) = s • ray hc x s t := by
  let l (a : ℝ) := ((a*s) • x,(0:X))
  have d (a : ℝ) : HasDerivAt l (s • (x,(0:X))) a := by
    simpa [l,smul_smul] using (hasDerivAt_id' a).smul_const (s • (x,(0:X)))
  have c : ContDiff ℝ 1 (posMap hc t) := (posMap_analytic hc af t).contDiff
  have e (a : ℝ) : HasDerivAt (fun b => posMap hc t (l b))
      (s • fderiv ℝ (posMap hc t) (l a) (x,0)) a := by
    rw [← map_smul]
    exact ((c.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt a (d a)
  have a : Continuous (fun a => s • fderiv ℝ (posMap hc t) (l a) (x,0)) :=
    continuous_const.smul (((c.continuous_fderiv one_ne_zero).comp
      (show Continuous l by unfold l; fun_prop)).clm_apply continuous_const)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => e b)
    (a.intervalIntegrable (0:ℝ) 1)
  have hz : posMap hc t (0,0) = 0 := congrArg Prod.fst (still hc af.contDiff f0 t)
  simpa only [ray,l,intervalIntegral.integral_smul,one_mul,zero_mul,zero_smul,hz,sub_zero] using eq.symm

def integrand (hc : Complete F) (hg : Complete G) (D : ℝ → X → X)
    (h : ℝ) (z x : X) (v : X × X) (s t : ℝ) : ℝ :=
  let y := hg.atTime t (s • x,0)
  let u := fderiv ℝ (hg.atTime t) (s • x,0) v
  let q := ray hg x s t
  let J := fderiv ℝ (posMap hc (h-t))
  ⟪z,s • fderiv ℝ J y u (0,D s q) + J y (0,fderiv ℝ (D s) q u.1)⟫_ℝ

theorem integrand_cont (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hd : ContDiff ℝ 1 (Function.uncurry D)) (h : ℝ) (z x : X) (v : X × X) :
    Continuous (Function.uncurry (integrand hc hg D h z x v)) := by
  let a := fun p : ℝ × ℝ => (p.2,p.1 • x,(0:X))
  let b := fun p : ℝ × ℝ => (h-p.2,Function.uncurry hg.atTime (a p))
  let d := fun p : ℝ × ℝ => (p.1,ray hg x p.1 p.2)
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := (continuous_const.sub continuous_snd).prodMk
    ((smooth_joint hg ag).continuous.comp ca)
  have cd : Continuous d := continuous_fst.prodMk (ray_cont hg ag x)
  have cu := ((smooth_jac hg ag).continuous.comp ca).clm_apply (continuous_const (y := v))
  have cc := (hd.continuous_fderiv one_ne_zero).comp cd
  change Continuous (fun p : ℝ × ℝ => integrand hc hg D h z x v p.1 p.2)
  simp only [integrand,Position.scaled_derivative hd]
  exact continuous_const.inner ((continuous_fst.smul ((((smooth_second hc af).continuous.comp cb).clm_apply
    cu).clm_apply (continuous_const.prodMk (hd.continuous.comp cd)))).add
      (((smooth_obs hc af).continuous.comp cb).clm_apply
        (continuous_const.prodMk (cc.clm_apply (continuous_const.prodMk cu.fst)))))

assert_kernel_only smooth_joint
assert_kernel_only smooth_jac
assert_kernel_only smooth_obs
assert_kernel_only smooth_second
assert_kernel_only ray_cont
assert_kernel_only ray_zero
assert_kernel_only ray_exact
assert_kernel_only integrand_cont

end Radial

end TetraStereo.Engine.RingSaddle.Passage
end
