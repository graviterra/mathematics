import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAveragePolynomial

/-! # The leading velocity obstruction at a return from rest -/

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

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}
variable {F : X → X} {A : X →L[ℝ] X} {D : ℝ → X → X} {m : ℕ}
    {y v q b : ℝ → X} {x : X} {hc : Complete F}

omit [FiniteDimensional ℝ X] in
theorem wronskian (ha : A.toLinearMap.IsSymmetric)
    (lin : Motion A y v) (sol : Motion F q b) (t : ℝ) :
    HasDerivAt (fun u => ⟪y u,b u⟫_ℝ - ⟪v u,q u⟫_ℝ) ⟪y t,F (q t)-A (q t)⟫_ℝ t := by
  have hs : ⟪A (y t),q t⟫_ℝ = ⟪y t,A (q t)⟫_ℝ := ha _ _
  convert ((lin.position t).inner ℝ (sol.velocity t)).sub
    ((lin.velocity t).inner ℝ (sol.position t)) using 1
  rw [inner_sub_right,hs]
  ring

theorem leading_average (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f₀ : F 0 = 0) (ha : A.toLinearMap.IsSymmetric)
    (hd : Continuous (Function.uncurry D))
    (he : ∀ s x, F (s • x) - A (s • x) = s^m • D s x)
    (rest : ∀ x, (hc.flow (x,0) h).2 = 0)
    (lin : Motion A y v) (hv : v 0 = 0) (hvh : v h = 0)
    (hr : ∀ t, ray hc x 0 t = y t) :
    (∫ t in (0:ℝ)..h, ⟪y t,D 0 (y t)⟫_ℝ) = 0 := by
  let g := fun s t => ⟪y t,D s (ray hc x s t)⟫_ℝ
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (lin.position t).continuousAt
  have cg : Continuous (Function.uncurry g) :=
    (cy.comp continuous_snd).inner (𝕜 := ℝ)
      (hd.comp (continuous_fst.prodMk (ray_cont hc af x)))
  have ci : Continuous (fun s => ∫ t in (0:ℝ)..h, g s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := g) cg 0 h
  have hs (s : ℝ) (hs : s ≠ 0) : (∫ t in (0:ℝ)..h, g s t) = 0 := by
    let z : X × X := (s • x,0)
    have d (t : ℝ) : HasDerivAt
        (fun u => ⟪y u,(hc.flow z u).2⟫_ℝ - ⟪v u,(hc.flow z u).1⟫_ℝ)
        (s^m * g s t) t := by
      have W := wronskian ha lin (hc.run z) t
      have e : (hc.flow z t).1 = s • ray hc x s t := ray_exact hc af f₀ x s t
      simpa only [e,he,real_inner_smul_right,g] using W
    have c : Continuous (fun t => s^m * g s t) :=
      continuous_const.mul (cg.comp (continuous_const.prodMk continuous_id'))
    have j := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => d t) (c.intervalIntegrable 0 h)
    rw [intervalIntegral.integral_const_mul] at j
    simp only [z,hc.start,rest,hv,hvh,inner_zero_right,inner_zero_left,sub_zero] at j
    exact (mul_eq_zero.mp j).resolve_left (pow_ne_zero _ hs)
  have hz : (∫ t in (0:ℝ)..h, g 0 t) = 0 := by
    apply tendsto_nhds_unique (ci.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s h
    exact (hs s h).symm
  simpa only [g,hr] using hz

assert_kernel_only wronskian
assert_kernel_only leading_average
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
