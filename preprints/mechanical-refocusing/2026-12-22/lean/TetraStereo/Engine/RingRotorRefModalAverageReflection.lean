import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageGradient

/-! # Reflection of the potential gives radial symmetry of every leading coefficient -/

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
theorem line_reflection (hw : Work F V) (x y : X)
    (he : ∀ t : ℝ, V (t • x) = V (t • y)) (s : ℝ) :
    ⟪x,F (s • x)⟫_ℝ = ⟪y,F (s • y)⟫_ℝ := by
  have d (z : X) : HasDerivAt (fun t : ℝ => V (t • z)) (-⟪z,F (s • z)⟫_ℝ) s := by
    have b : HasDerivAt (fun t : ℝ => t • z) z s := by
      simpa using (hasDerivAt_id' s).smul_const z
    have e := (hw _).comp_hasDerivAt s b
    simpa only [Function.comp_def,innerSL_apply_apply,inner_neg_left,
      real_inner_comm z (F (s • z))] using e
  have e := d x
  simp_rw [he] at e
  exact neg_injective (e.unique (d y))

omit [FiniteDimensional ℝ X] in
theorem leading_reflection (af : AnalyticOnNhd ℝ F univ) (hw : Work F V)
    (ha : fderiv ℝ F 0 = A) (h : Leading (fun z => F z - A z) (m+1) B)
    (x y : X) (he : ∀ t : ℝ, V (t • x) = V (t • y)) :
    ⟪x,B x⟫_ℝ = ⟪y,B y⟫_ℝ := by
  have l (z : X) : HasDerivAt (fun t : ℝ => ⟪z,F (t • z)⟫_ℝ) ⟪z,A z⟫_ℝ 0 := by
    have b : HasDerivAt (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
    have d := (af 0 (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 b
      (by simp)
    simpa only [Function.comp_def,ha,innerSL_apply_apply] using
      (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt (0:ℝ) d
  have r := line_reflection hw x y he
  have e := l x
  simp_rw [r] at e
  have a := e.unique (l y)
  have c (z : X) := (innerSL ℝ z).continuous.continuousAt.tendsto.comp (h.ray z)
  apply tendsto_nhds_unique (c x)
  apply (c y).congr
  intro s
  simp only [Function.comp_def,innerSL_apply_apply,real_inner_smul_right,inner_sub_right,
    map_smul,r,a]

assert_kernel_only line_reflection
assert_kernel_only leading_reflection
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
