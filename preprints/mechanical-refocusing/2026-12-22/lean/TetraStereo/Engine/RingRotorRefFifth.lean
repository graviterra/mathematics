import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClassification
import TetraStereo.Engine.RingRotorRefCutoff

/-!
# The fifth force coefficient distinguishes amplitude from smoothing radius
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

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}

variable {j : ℕ} {s : ℝ} {S : X →L[ℝ] X}
    {N : ℝ → X → X} {W : Submodule ℝ X}

namespace Bond
variable (bnd : Bond X Y)

def fifth (s : ℝ) (y : X) :=
  let r := bnd.r (s • y)
  let a := bnd.a
  (bnd.k*bnd.rest*‖bnd.J y‖^4 * (r+2*a) / (2*a^3*r*(r+a)^2)) • bnd.J.adjoint (bnd.J y)

theorem fifth_cont (y : X) : Continuous fun s => bnd.fifth s y := by
  have ha := bnd.ha
  have hc : Continuous bnd.r := by unfold r;fun_prop
  have hp (s : ℝ) : 2*bnd.a^3*bnd.r (s • y)*(bnd.r (s • y)+bnd.a)^2 ≠ 0 := by
    have h := bnd.positive (s • y)
    positivity
  unfold fifth
  dsimp only
  exact (Continuous.div (by fun_prop) (by fun_prop) hp).smul continuous_const

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem r_zero : bnd.r 0 = bnd.a := by
  simp [r,Real.sqrt_sq bnd.ha.le]

theorem rem_fifth (s : ℝ) (y : X) :
    bnd.remainder s y = bnd.remainder 0 y - (s^2) • bnd.fifth s y := by
  dsimp only [remainder,fifth]
  rw [zero_smul,r_zero,smul_smul,← sub_smul]
  congr 1
  have ha := bnd.ha
  have hr := bnd.positive (s • y)
  have hx : 0 < bnd.r (s • y)+bnd.a := add_pos hr ha
  have hz := bnd.length_sq (s • y)
  rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hz
  have h1 : s^2 * ‖bnd.J y‖^2 = (bnd.r (s • y)-bnd.a)*(bnd.r (s • y)+bnd.a) := by
    linear_combination -hz
  rw [show ‖bnd.J y‖^4 = ‖bnd.J y‖^2 * ‖bnd.J y‖^2 by ring,
    ← mul_div_assoc,← mul_assoc,← mul_assoc,← mul_assoc, mul_comm (s^2) (bnd.k*bnd.rest),
    mul_assoc _ (s^2),h1]
  field_simp
  ring

end Bond

assert_kernel_only Bond.fifth_cont
assert_kernel_only Bond.r_zero
assert_kernel_only Bond.rem_fifth

end TetraStereo.Engine.RingSaddle.Passage
end
