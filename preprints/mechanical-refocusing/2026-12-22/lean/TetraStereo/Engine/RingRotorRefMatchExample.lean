import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMatchLine

/-!
# A nonlinear pair with noncommuting linear parts

A positive-rest bond acts in the third coordinate. The first model has
frequency 3 on (1,0,0), the second has frequency 5 on (3/5,4/5,0).
Both remaining dark frequencies are 1. The models give equal observations
at π while replacing 5 by 2 makes the reports different.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Rotated.Example

open Real
open scoped InnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
def a : Space := EuclideanSpace.single 0 1
def b : Space := (3/5:ℝ) • a + (4/5:ℝ) • EuclideanSpace.single 1 1
def c : Space := EuclideanSpace.single 2 1

def edge (_ : Unit) : Bond Space ℝ where
  J := innerSL ℝ c
  k := 1
  rest := 1
  a := 1
  hk := one_pos
  hr := one_pos
  ha := one_pos

def T := detector {()} edge
def linear (d : Space) (k : ℝ) := background d k + T
def field (d : Space) (k : ℝ) := mixed {()} edge (background d k)
def baseline := mixed {()} edge (-ContinuousLinearMap.id ℝ Space)

theorem unit_a : ⟪a,a⟫_ℝ = 1 := by simp [a]
theorem unit_b : ⟪b,b⟫_ℝ = 1 := by
  simp only [b,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  norm_num [a,EuclideanSpace.inner_single_left]

theorem dark_a : T a = 0 := by
  rw [T,detector_iff]
  simp [edge,c,a,EuclideanSpace.inner_single_left]

theorem dark_b : T b = 0 := by
  rw [T,detector_iff]
  simp [edge,c,a,b,EuclideanSpace.inner_single_left]

theorem original : observation baseline {π} = observation (field a 3) {π} := by
  have odd₃ := cos_nat_mul_pi 3
  norm_num at odd₃
  exact (dark_line_iff {()} edge unit_a dark_a (by norm_num : (0:ℝ) < 3)).mpr odd₃

theorem aliased : observation (field a 3) {π} = observation (field b 5) {π} := by
  have odd₅ := cos_nat_mul_pi 5
  norm_num at odd₅
  exact original.symm.trans
    ((dark_line_iff {()} edge unit_b dark_b (by norm_num : (0:ℝ) < 5)).mpr odd₅)

theorem distinguished : observation (field a 3) {π} ≠ observation (field b 2) {π} := by
  intro h
  have bad := (dark_line_iff {()} edge unit_b dark_b (by norm_num : (0:ℝ) < 2)).mp
    (original.trans h)
  norm_num at bad

theorem noncommuting :
    linear a 3 (linear b 5 a) ≠ linear b 5 (linear a 3 a) := by
  intro he
  simp only [linear,ContinuousLinearMap.add_apply,apply_background,map_add,map_neg,map_smul,
    dark_a,dark_b,add_zero] at he
  have h := congrArg (fun x : Space => x 1) he
  norm_num [a,b,inner_add_left,inner_add_right,inner_neg_right,real_inner_smul_left,
    real_inner_smul_right,EuclideanSpace.inner_single_left] at h

theorem different : field a 3 ≠ field b 5 := by
  intro he
  have h := congrFun he a
  simp only [field,mixed,add_left_inj] at h
  have hh := congrArg (fun x : Space => x 1) h
  norm_num [apply_background,a,b,inner_add_left,real_inner_smul_left,
    EuclideanSpace.inner_single_left] at hh

theorem nonlinear (d : Space) (k : ℝ) : field d k ((2:ℝ) • c) ≠ (2:ℝ) • field d k c := by
  intro he
  have hr : bondResponse {()} edge ((2:ℝ) • c) = (2:ℝ) • bondResponse {()} edge c := by
    rw [← mixed_residual {()} edge (background d k)]
    unfold field at he
    simp only [Pi.sub_apply,he,map_smul,smul_sub]
  have h := congrArg (fun x : Space => ⟪x,c⟫_ℝ) hr
  norm_num [bondResponse,Bond.r,edge,c,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,EuclideanSpace.inner_single_left] at h
  have h₂ : 0 < Real.sqrt 2 := by positivity
  have h₅ : 0 < Real.sqrt 5 := by positivity
  field_simp at h
  linarith [Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2:ℝ) < 5)]

assert_kernel_only Space
assert_kernel_only a
assert_kernel_only b
assert_kernel_only c
assert_kernel_only edge
assert_kernel_only T
assert_kernel_only linear
assert_kernel_only field
assert_kernel_only baseline
assert_kernel_only unit_a
assert_kernel_only unit_b
assert_kernel_only dark_a
assert_kernel_only dark_b
assert_kernel_only original
assert_kernel_only aliased
assert_kernel_only distinguished
assert_kernel_only noncommuting
assert_kernel_only different
assert_kernel_only nonlinear

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Rotated.Example
end
