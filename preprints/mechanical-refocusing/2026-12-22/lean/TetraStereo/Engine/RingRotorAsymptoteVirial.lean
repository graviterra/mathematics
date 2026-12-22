import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteBond

/-!
# A bond's radial correction has a bounded size and a linearly growing virial
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {x y : X} {σ : ℝ}

namespace Bond
variable (e : Bond X Y)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem radial (x : X) : ‖e.J x‖ ≤ e.r x ∧ ‖e.J x‖ - e.a ≤ ‖e.J x‖^2 / e.r x := by
  have hp := e.positive x
  have hn : ‖e.J x‖ ≤ e.r x := by nlinarith only [e.length_sq x,hp,sq_nonneg e.a]
  have ha : e.a ≤ e.r x := by nlinarith only [e.length_sq x,hp,sq_nonneg ‖e.J x‖]
  refine ⟨hn,(le_div_iff₀ hp).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,mul_le_mul_of_nonneg_left ha e.ha.le,
    e.length_sq x]

theorem offset : Offset e.force e.linear (e.k*e.rest*‖e.J.adjoint‖) := by
  constructor
  · intro x y
    simp [linear]
    rw [real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  · intro x
    have hk := e.hk
    have hr := e.hr
    have hp := e.positive x
    rw [force,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (e.J.adjoint.le_opNorm _) (by positivity :
      0 ≤ e.k*e.rest/e.r x)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hp,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (e.radial x).1 (by positivity)

theorem detects (hs : ‖e.J.adjoint‖/e.rest ≤ σ) :
    Detects e.force e.linear e.linear σ (σ * (e.k * e.rest) * e.a) := by
  intro x
  have hk := e.hk
  have hr := e.hr
  have hd := (div_le_iff₀ hr).mp hs
  have hn := (div_nonneg (norm_nonneg e.J.adjoint) hr.le).trans hs
  have he : e.k * ‖e.J.adjoint‖ ≤ σ * (e.k * e.rest) := by
    linarith only [mul_le_mul_of_nonneg_left hd hk.le]
  rw [force,add_sub_cancel_left,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  have eq : ‖e.linear x‖ = e.k * ‖e.J.adjoint (e.J x)‖ := by
    simp [linear,norm_smul,abs_of_pos hk]
  rw [eq]
  have lo := mul_le_mul_of_nonneg_left (e.radial x).2
    (show 0 ≤ σ*(e.k*e.rest) by positivity)
  have hi := mul_le_mul_of_nonneg_left (e.J.adjoint.le_opNorm (e.J x)) hk.le
  simp only [div_eq_mul_inv] at lo ⊢
  linarith only [lo,hi,mul_le_mul_of_nonneg_right he (norm_nonneg (e.J x))]
end Bond

assert_kernel_only Bond.radial
assert_kernel_only Bond.offset
assert_kernel_only Bond.detects

end TetraStereo.Engine.RingSaddle.Passage
end
