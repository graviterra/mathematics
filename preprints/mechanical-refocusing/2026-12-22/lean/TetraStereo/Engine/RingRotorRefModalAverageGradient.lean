import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageScale

/-! # A radial test determines a leading conservative force -/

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
open Fourier
variable {G B : X → X} {V : X → ℝ}

omit [FiniteDimensional ℝ X] in
theorem differential_symmetric (h : Leading G (m+1) B)
    (sym : ∀ x y z, ⟪fderiv ℝ G x y,z⟫_ℝ = ⟪fderiv ℝ G x z,y⟫_ℝ)
    (x y z : X) : ⟪fderiv ℝ B x y,z⟫_ℝ = ⟪fderiv ℝ B x z,y⟫_ℝ := by
  have t (a b : X) := (show Continuous (fun T : X →L[ℝ] X => ⟪T a,b⟫_ℝ) by
    fun_prop).continuousAt.tendsto.comp (h.derivative x)
  apply tendsto_nhds_unique (t y z)
  apply (t z y).congr
  intro s
  simp only [Function.comp_def,ContinuousLinearMap.smul_apply,real_inner_smul_left,sym _ z y]

omit [FiniteDimensional ℝ X] in
theorem force_zero (h : Leading G (m+1) B)
    (sym : ∀ x y z, ⟪fderiv ℝ G x y,z⟫_ℝ = ⟪fderiv ℝ G x z,y⟫_ℝ)
    (hz : ∀ x, ⟪x,B x⟫_ℝ = 0) : B = 0 := by
  have df := h.smooth.differentiable (by simp)
  funext x
  have e : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have k := (df x).hasFDerivAt.comp_hasDerivAt_of_eq 1 e (by simp)
  simp only [Function.comp_def,h.hom] at k
  have ee : fderiv ℝ B x x = ((m:ℝ)+1) • B x := by
    simpa using k.unique ((hasDerivAt_pow (m+1) (1:ℝ)).smul_const (B x))
  have d : HasDerivAt (fun t : ℝ => x + t • B x) (B x) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (B x)).const_add x
  have f := d.inner ℝ ((df x).hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp))
  simp only [Function.comp_def,hz,zero_smul,add_zero] at f
  have r := f.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [real_inner_comm (fderiv ℝ B x (B x)) x,differential_symmetric h sym,ee,
    real_inner_smul_left] at r
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  apply (mul_eq_zero.mp (show ((m:ℝ)+2)*⟪B x,B x⟫_ℝ = 0 by linarith)).resolve_left
  positivity

omit [FiniteDimensional ℝ X] in
theorem residual_symmetric (af : AnalyticOnNhd ℝ F univ) (hw : Work F V)
    (ha : fderiv ℝ F 0 = A) (x y z : X) :
    ⟪fderiv ℝ (fun t => F t - A t) x y,z⟫_ℝ = ⟪fderiv ℝ (fun t => F t - A t) x z,y⟫_ℝ := by
  have e := ((af x (mem_univ _)).differentiableAt.hasFDerivAt.sub A.hasFDerivAt).fderiv
  change ⟪fderiv ℝ (F - ⇑A) x y,z⟫_ℝ = ⟪fderiv ℝ (F - ⇑A) x z,y⟫_ℝ
  rw [e]
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,← ha,
    Census.symmetric hw af.contDiff _ y z]

assert_kernel_only differential_symmetric
assert_kernel_only force_zero
assert_kernel_only residual_symmetric
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
