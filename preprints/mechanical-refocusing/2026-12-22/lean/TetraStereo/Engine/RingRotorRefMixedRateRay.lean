import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateCoefficient

/-! # Exact mixed differential response along an arbitrary resting direction -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate

open Set Filter Asymptotics Endpoint Refocus Modal Stability
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {v : κ → X} {w : κ → ℝ} {d : κ → ι → ℝ}
    {y : ι → Y} {S C : κ → ℝ → ℝ} {F G : X → X} {j l : ℕ}

open Radial

theorem rest_formula {U : X → ℝ} {A T : X →L[ℝ] X}
    (a : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (hh : 0 < h)
    {D : ℝ → X → X} (hn : 0 < n) (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) = s^(n+1) • D s x)
    (x z : X) {l : ℝ} (ef : fderiv ℝ F 0 z = l • z) (eg : fderiv ℝ G 0 z = l • z)
    {R B : ℝ → ℝ} (b : Motion (fun t => l*t) R B) (r0 : R 0 = 0) (b0 : B 0 = 1) :
    let V := (R h • z,(-B h) • z)
    Stability.read a.complete h x z V n - Stability.read hg h x z V n =
      ∫ t in (0:ℝ)..h, R (h-t)^2 * ⟪z,fderiv ℝ (D 0) (ray hg x 0 t) z⟫_ℝ := by
  intro V
  apply take_coeff (analytic_signal af a.complete h x z V) (analytic_signal ag hg h x z V) hn
  have ct : Continuous (fun s => ∫ t in (0:ℝ)..h, integrand a.complete hg D h z x V s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := integrand a.complete hg D h z x V) (integrand_cont a.complete hg af ag hd h z x V) 0 h
  have eq : (∫ t in (0:ℝ)..h, integrand a.complete hg D h z x V 0 t) =
      ∫ t in (0:ℝ)..h, R (h-t)^2 * ⟪z,fderiv ℝ (D 0) (ray hg x 0 t) z⟫_ℝ := by
    apply intervalIntegral.integral_congr
    intro t _
    have j : (fderiv ℝ (hg.atTime t) (0,0) V).1 = R (h-t) • z := by
      simpa only [sub_zero,V] using eigen_tangent hg ag g0 eg (b.reverse h) t
    simp only [integrand,zero_smul,zero_add,still hg ag.contDiff g0,j,map_smul,
      eigen_output a.complete af a.work f0 ef b r0 b0,real_inner_smul_right]
    ring
  rw [← eq]
  apply (ct.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e := integral_eq a hg af ag g0 (mem_univ _) hh.ne' (perpendicular_univ z A T) hd
    (m := n) (by intro u y; simp [he]) (show s ≠ 0 from hs) x V
  simpa only [Stability.signal,abs_of_pos hh,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    real_inner_smul_right,inner_sub_right,smul_eq_mul] using e

assert_kernel_only rest_formula
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
