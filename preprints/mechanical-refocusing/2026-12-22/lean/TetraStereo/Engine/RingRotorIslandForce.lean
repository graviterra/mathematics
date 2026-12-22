import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorIslandExtension
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The physical force on and off a trapped region
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ} [FiniteDimensional ℝ X]

open InnerProductSpace

def accel (U : X → ℝ) (x : X) := -(toDual ℝ X).symm (fderiv ℝ U x)

theorem accel_work (h : Differentiable ℝ U) : Work (accel U) U := by
  intro x
  have hd : innerSL ℝ (-accel U x) = fderiv ℝ U x := by
    rw [accel,neg_neg]
    exact (toDual ℝ X).apply_symm_apply _
  rw [hd]
  exact (h x).hasFDerivAt

theorem accel_reg (h : ContDiff ℝ 2 U) : ContDiff ℝ 1 (accel U) := by
  let J : StrongDual ℝ X →L[ℝ] X := (toDual ℝ X).symm.toLinearIsometry.toContinuousLinearMap
  exact ((h.fderiv_right (m := 1) (by norm_num)).continuousLinearMap_comp J).neg

theorem Island.force (h : Island U D E) (hB : B < E) (hx : x ∈ inside U D B) :
    accel (extend U D E B) x = accel U x := by
  have he : extend U D E B =ᶠ[𝓝 x] U := by
    filter_upwards [(h.level B).mem_nhds hx] with y hy
    exact on_core hB hy
  simp only [accel,he.fderiv_eq]

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem Island.level_iff (hB : B < E) :
    extend U D E B x < B ↔ x ∈ inside U D B := by
  have ht : B ≤ outside E x := hB.le.trans (le_add_of_nonneg_right (sq_nonneg _))
  constructor
  · intro h
    by_cases hx : x ∈ D
    · refine ⟨hx,lt_of_not_ge fun hi => h.not_ge ?_⟩
      have m : 0 ≤ blend B E (U x) := Real.smoothTransition.nonneg _
      have n : 0 ≤ 1 - blend B E (U x) := sub_nonneg.mpr (Real.smoothTransition.le_one _)
      rw [extend,if_pos hx]
      linarith only [mul_le_mul_of_nonneg_left hi m, mul_le_mul_of_nonneg_left ht n]
    · rw [extend,if_neg hx] at h
      exact (ht.not_gt h).elim
  · intro hx
    rw [on_core hB hx]
    exact hx.2

assert_kernel_only accel_work
assert_kernel_only accel_reg
assert_kernel_only Island.force
assert_kernel_only Island.level_iff

end TetraStereo.Engine.RingSaddle.Passage
end
