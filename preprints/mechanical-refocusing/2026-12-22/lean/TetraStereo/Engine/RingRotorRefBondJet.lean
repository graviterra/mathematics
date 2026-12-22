import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExpansion
import Mathlib.Tactic.LinearCombination

/-!
# The sign and exact size of the first nonlinear bond term
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

open MeasureTheory
variable {s : ℝ}

variable {P : X →L[ℝ] X} {N : ℝ → X → X}

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

namespace Bond
variable (e : Bond X Y)

/-- Derivative at zero separation. The letter a denotes the softening radius. -/
def near : X →L[ℝ] X := e.linear + (e.k*e.rest/e.a) • (e.J.adjoint.comp e.J)

def remainder (s : ℝ) (y : X) :=
  let r := e.r (s • y)
  (e.k*e.rest*‖e.J y‖^2/(e.a*r*(r+e.a))) • e.J.adjoint (e.J y)

theorem continuous_remainder : Continuous (Function.uncurry e.remainder) := by
  have ha := e.ha
  have hc : Continuous e.r := by unfold r;fun_prop
  have hp : ∀ y : ℝ × X, e.a * e.r (y.1 • y.2) * (e.r (y.1 • y.2) + e.a) ≠ 0 :=
    fun y => (mul_pos (mul_pos ha (e.positive _)) (add_pos (e.positive _) ha)).ne'
  unfold Function.uncurry remainder
  dsimp only
  exact Continuous.smul (Continuous.div (by fun_prop) (by fun_prop) hp) (by fun_prop)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem scale_identity (s : ℝ) (y : X) :
    (e.k * e.rest / e.r (s • y)) * s =
      s * (e.k * e.rest / e.a) -
      s^3 * (e.k*e.rest*‖e.J y‖^2/(e.a*e.r (s • y)*(e.r (s • y)+e.a))) := by
  have hy := e.length_sq (s • y)
  rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hy
  have ha := e.ha
  have hr := e.positive (s • y)
  have hn : 0 < e.r (s • y) + e.a := by positivity
  field_simp
  linear_combination -s * e.k * e.rest * hy

theorem scaled_force (s : ℝ) (y : X) :
    e.force (s • y) = s • e.near y - (s^3) • e.remainder s y := by
  simp only [force,near,remainder,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,map_smul,smul_add,smul_smul]
  rw [e.scale_identity,sub_smul,add_sub_assoc]

theorem quartic (y : X) :
    ⟪y,e.remainder 0 y⟫_ℝ = e.k*e.rest/(2*e.a^3)*‖e.J y‖^4 := by
  have ha := e.ha
  have hr : e.r 0 = e.a := by simp [r,Real.sqrt_sq ha.le]
  simp only [remainder,zero_smul,hr,real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem quartic_nonneg (y : X) : 0 ≤ ⟪y,e.remainder 0 y⟫_ℝ := by
  rw [e.quartic]
  have hk := e.hk
  have hr := e.hr
  have ha := e.ha
  positivity

theorem quartic_zero (y : X) : ⟪y,e.remainder 0 y⟫_ℝ = 0 ↔ e.J y = 0 := by
  have hk := e.hk
  have hr := e.hr
  have ha := e.ha
  have hp : 0 < e.k*e.rest/(2*e.a^3) := by positivity
  rw [e.quartic]
  simp [hp.ne']

end Bond

assert_kernel_only Bond.continuous_remainder
assert_kernel_only Bond.scale_identity
assert_kernel_only Bond.scaled_force
assert_kernel_only Bond.quartic
assert_kernel_only Bond.quartic_nonneg
assert_kernel_only Bond.quartic_zero

end TetraStereo.Engine.RingSaddle.Passage
end
