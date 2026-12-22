import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteCriterion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# A bond of nonzero rest length with smooth distance at coincidence
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology


open scoped InnerProductSpace

/-- In mass-weighted coordinates J takes the physical difference of
the two atom positions. Length is regularized only at the scale a. -/
structure Bond (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  J : X →L[ℝ] Y
  k : ℝ
  rest : ℝ
  a : ℝ
  hk : 0 < k
  hr : 0 < rest
  ha : 0 < a

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {x y : X} {σ : ℝ}

namespace Bond
variable (e : Bond X Y)

def r (x : X) := Real.sqrt (‖e.J x‖^2 + e.a^2)

def energy (x : X) := e.k/2 * ‖e.J x‖^2 - e.k*e.rest * e.r x

def linear : X →L[ℝ] X := (-e.k) • (e.J.adjoint.comp e.J)

def force (x : X) := e.linear x + (e.k*e.rest / e.r x) • e.J.adjoint (e.J x)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem length_sq (x : X) : (e.r x)^2 = ‖e.J x‖^2 + e.a^2 :=
  Real.sq_sqrt (by positivity)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem positive (x : X) : 0 < e.r x := by
  have ha := e.ha
  unfold r
  positivity

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem energy_eq (x : X) : e.energy x =
    e.k/2 * ((e.r x - e.rest)^2 - (e.a^2 + e.rest^2)) := by
  unfold energy
  rw [sub_sq,e.length_sq]
  ring

theorem regular : ContDiff ℝ 1 e.force := by
  have hs : ContDiff ℝ 1 e.r := by
    have ha := e.ha
    exact ((e.J.contDiff.norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity)
  exact e.linear.contDiff.add ((contDiff_const.div hs fun x => (e.positive x).ne').smul
    (e.J.adjoint.contDiff.comp e.J.contDiff))

theorem work : Work e.force e.energy := by
  intro x
  have ha := e.ha
  have hr := e.positive x
  have d := (e.J.hasFDerivAt (x := x)).norm_sq
  have q := (d.add_const (e.a^2)).sqrt (by positivity)
  convert (d.const_mul (e.k/2)).sub (q.const_mul (e.k*e.rest)) using 1
  apply ContinuousLinearMap.ext
  intro y
  simp [force,linear,ContinuousLinearMap.adjoint_inner_left,r]
  unfold r at hr
  field_simp
  ring
end Bond

assert_kernel_only Bond.length_sq
assert_kernel_only Bond.positive
assert_kernel_only Bond.energy_eq
assert_kernel_only Bond.regular
assert_kernel_only Bond.work

end TetraStereo.Engine.RingSaddle.Passage
end
