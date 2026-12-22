import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionCoefficient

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


theorem interchange {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ 2 k)
    {b : ℝ → ℝ} {c : ℝ}
    (h₁ : ∀ u, HasDerivAt (fun r => k (r,u)) (b u) t)
    (h₂ : HasDerivAt b c 0) :
    HasDerivAt (fun r => deriv (fun u => k (r,u)) 0) c t := by
  have hf := hk.differentiable (by decide)
  have hd : ContDiff ℝ 1 (fderiv ℝ k) := hk.fderiv_right (by norm_num)
  have df := hd.differentiable one_ne_zero
  have g : b = fun u => fderiv ℝ k (t,u) (1,0) := by
    funext u
    exact (h₁ u).unique ((hf _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u)))
  have v : (fun r => deriv (fun u => k (r,u)) 0) =
      fun r => fderiv ℝ k (r,0) (0,1) := by
    funext r
    exact ((hf _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) r).prodMk (hasDerivAt_id' (0:ℝ)))).deriv
  rw [g] at h₂
  rw [v]
  have e := h₂.unique (((df _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) t).prodMk (hasDerivAt_id' (0:ℝ)))).clm_apply
      (hasDerivAt_const (0:ℝ) (1,0)))
  simp only [map_zero,add_zero] at e
  rw [e,hk.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    (0,1) (1,0)]
  simpa only [map_zero,add_zero,Function.comp_apply] using
    (((df _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))).clm_apply
        (hasDerivAt_const t (0,1)))

theorem switch_deriv (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (y : X × X) (h t : ℝ) :
    HasDerivAt (fun u => posMap hc (h-u) (hg.atTime u y))
      (fderiv ℝ (posMap hc (h-t)) (hg.atTime t y)
        (0,G ((hg.atTime t y).1) - F ((hg.atTime t y).1))) t := by
  let M := fun p : ℝ × X × X => posMap hc (h-p.1) p.2
  let a := hg.atTime t y
  have dm : Differentiable ℝ M :=
    ((show ContDiff ℝ 1 (fun p : ℝ × X × X => hc.flow p.2 p.1) from
      (hc.analytic_flow af).contDiff).comp
        (show ContDiff ℝ 1 (fun p : ℝ × X × X => (h-p.1,p.2)) by fun_prop)).fst.differentiable
          one_ne_zero
  have e : (fun u => M (u,hc.flow a (u-t))) = fun _ => posMap hc (h-t) a := by
    funext u
    change (hc.atTime (h-u) (hc.atTime (u-t) a)).1 = _
    rw [← hc.at_add af.contDiff,show u-t+(h-u) = h-t by ring]
    rfl
  have r : HasDerivAt (fun u => hc.flow a (u-t)) (Flight.field F a) t := by
    simpa only [sub_self,hc.start,one_smul,Function.comp_def] using
      ((hc.solves a (t-t)).scomp (h := fun u => u-t) t ((hasDerivAt_id' t).sub_const t))
  have b := (dm _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk r)
  simp only [Function.comp_def,sub_self,hc.start] at b
  rw [e] at b
  have bz := b.unique (hasDerivAt_const t _)
  have d := (dm (t,a)).hasFDerivAt.comp a
    ((hasFDerivAt_const (𝕜 := ℝ) t a).prodMk (hasFDerivAt_id a))
  have d' : fderiv ℝ (posMap hc (h-t)) a =
      (fderiv ℝ M (t,a)).comp (ContinuousLinearMap.inr ℝ ℝ (X × X)) := by
    exact d.fderiv
  have v := (dm _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hg.solves y t))
  convert v using 1
  change fderiv ℝ (posMap hc (h-t)) a (0,G a.1-F a.1) = fderiv ℝ M (t,a) (1,Flight.field G a)
  rw [d']
  change fderiv ℝ M (t,a) (0,0,G a.1-F a.1) = _
  rw [show ((0:ℝ),(0:X),G a.1-F a.1) = ((1:ℝ),Flight.field G a) - (1,Flight.field F a) by
    simp [Flight.field,Prod.mk_sub_mk],map_sub,bz,sub_zero]

theorem quiet_vertical (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ) (hl : h ∈ L) (hn : h ≠ 0)
    (hz : z ∈ (quiet A T L)ᗮ) {d : X} (hd : d ∈ quiet A T L)
    (y : X × X) (t : ℝ) :
    ⟪z,fderiv ℝ (posMap r.complete t) y (0,d)⟫_ℝ = 0 := by
  have e : (fun u : ℝ => ⟪z,posMap r.complete t (y+u • ((0:X),d))⟫_ℝ) =
      fun _ => ⟪z,posMap r.complete t y⟫_ℝ := by
    funext u
    have a := r.same_outside (G := F) hl hn (fun x => by simp)
      (r.complete.run (y+u • ((0:X),d))) (r.complete.run y)
      (by simp [r.complete.start]) (by simpa [r.complete.start] using (quiet A T L).smul_mem u hd) t
    rw [← sub_eq_zero,← inner_sub_right,real_inner_comm]
    exact hz _ a.1
  have u : HasDerivAt (fun a : ℝ => y + a • ((0:X),d)) ((0:X),d) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const ((0:X),d)).const_add y
  have b := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((show DifferentiableAt ℝ (posMap r.complete t) (y+(0:ℝ) • ((0:X),d)) from
      (posMap_analytic r.complete af t _ (mem_univ _)).differentiableAt).hasFDerivAt.comp_hasDerivAt (0:ℝ) u)
  simp only [Function.comp_def,innerSL_apply_apply,zero_smul,add_zero] at b
  rw [e] at b
  exact b.unique (hasDerivAt_const _ _)

assert_kernel_only interchange
assert_kernel_only switch_deriv
assert_kernel_only quiet_vertical

end Radial

end TetraStereo.Engine.RingSaddle.Passage
end
