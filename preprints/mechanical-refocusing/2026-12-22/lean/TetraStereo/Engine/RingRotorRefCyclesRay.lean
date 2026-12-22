import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportKernel
import TetraStereo.Engine.RingRotorRefClockWave

/-!
# One free input tests all mixed modal integrals
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

open Radial

theorem rays (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (_hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    : ∃ B : ℝ → X →L[ℝ] X, (∀ x, Continuous (fun t => B t x)) ∧
      (∀ (z : X) (w : ℝ) (a : Clock.Wave w), near I e H z = w • z →
        (∀ t, B t z = a.C t • z) ∧ fderiv ℝ (posMap (splitField I e H hh).complete |h|)
          (0,0) (0,z) = a.S |h| • z) ∧
      (∀ (z y : X) (w u : ℝ) (a : Clock.Wave w) (b : Clock.Wave u),
        near I e H z = w • z → near I e H y = u • y → ∀ (c : ℝ → ℝ),
        (c = b.C ∨ c = b.S) → ∀ x,
        (∫ t in (0:ℝ)..|h|, a.S (|h|-t) * c t *
          ⟪z, fderiv ℝ (delta I e H K f P (j+1) 0) (B t x) y⟫_ℝ) = 0) := by
  have r := splitField I e H hh
  have g := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  have cr := mixed_cubic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have cg := mixed_cubic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  let B := fun t => (fderiv ℝ (posMap g.complete t) (0,0)).comp (ContinuousLinearMap.inl ℝ X X)
  have eB (x t) : B t x = ray g.complete x 0 t := (ray_zero _ _ _).symm
  have ef (z : X) {w : ℝ} (ez : near I e H z = w • z) :
      fderiv ℝ (field I e H) 0 z = w • z := (DFunLike.congr_fun (cr.derivative r.regular) z).trans ez
  have eg (z : X) {w : ℝ} (ez : near I e H z = w • z) :
      fderiv ℝ (field K f P) 0 z = w • z := by
    rw [← ez,cn]
    exact DFunLike.congr_fun (cg.derivative g.regular) z
  refine ⟨B,fun x => ?_,?_,?_⟩
  · simp only [eB]
    exact (ray_cont g.complete ag x).comp (continuous_const.prodMk continuous_id')
  · intro z w a ez
    refine ⟨fun t => (eB z t).trans (eigen_rest g.complete ag cg.still (eg z ez)
      a.motion a.S0 a.C0 t),?_⟩
    have p := eigen_tangent r.complete af cr.still (ef z ez) a.motion |h|
    rw [a.S0,a.C0,zero_smul,one_smul] at p
    have d := (r.complete.analytic_atTime af |h| (0,0) (mem_univ _)).differentiableAt.hasFDerivAt
    exact (DFunLike.congr_fun d.fst.fderiv (0,z)).trans p
  intro z y w u a b ez ey c hc' x
  obtain ⟨p,mp⟩ : ∃ p, Motion (fun x => u*x) c p := by
    rcases hc' with rfl|rfl
    · exact ⟨fun t => u*b.S t,b.motion.velocity,fun t => (b.motion.position t).const_mul u⟩
    exact ⟨_,b.motion⟩
  let v := (c 0 • y,p 0 • y)
  have e := integral_zero (m := 2*(j+1)) r g.complete af ag cg.still (mem_univ h) hn
    (perpendicular_univ z _ _) (delta_smooth I e H K f P (j+1))
    (fun s x => by
      have eq := Modal.remainder he hf cn j lo s x
      unfold field at eq
      rw [eq,sub_self]
      exact Submodule.zero_mem _)
    (hs.lower (by omega)) x v
  refine Eq.trans ?_ e
  apply intervalIntegral.integral_congr
  intro t _
  have l : (fderiv ℝ (g.complete.atTime t) (0,0) v).1 = c t • y :=
    eigen_tangent g.complete ag cg.still (eg y ey) mp t
  simp only [Radial.integrand,eB,zero_smul,zero_add,still g.complete g.regular cg.still,l,map_smul,
    eigen_output r.complete af r.work cr.still (ef z ez) a.motion a.S0 a.C0,real_inner_smul_right]
  ring

assert_kernel_only rays

end Extended
end Reversal
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
