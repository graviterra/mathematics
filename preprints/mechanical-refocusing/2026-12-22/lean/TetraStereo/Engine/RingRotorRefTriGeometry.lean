import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriSetup

/-!
# Three equal masses in center-of-mass coordinates
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Refocus
open scoped InnerProductSpace Real
open Real (sin cos)
namespace Triangle


/-- Three equal masses in their center-of-mass frame. -/
def first (x : Plane) := Real.sqrt 2 / 2 * x 0 + Real.sqrt 6 / 6 * x 1
def second (x : Plane) := -(Real.sqrt 2 / 2) * x 0 + Real.sqrt 6 / 6 * x 1
def third (x : Plane) := -(Real.sqrt 6 / 3) * x 1

theorem center (x : Plane) : first x + second x + third x = 0 := by
  unfold first second third
  ring

theorem mass_norm (x : Plane) : ‖x‖^2 = (x 0)^2+(x 1)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  calc
    ⟪x,x⟫_ℝ = ⟪x 0 • a + x 1 • b,x⟫_ℝ := congrArg (fun y => ⟪y,x⟫_ℝ) (split_coord x)
    _ = _ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,a_read,b_read];ring

theorem isometry (v : Plane) : (first v)^2+(second v)^2+(third v)^2 = ‖v‖^2 := by
  rw [mass_norm]
  unfold first second third
  linear_combination (v 0 ^ 2/2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)) +
    (v 1 ^ 2/6) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6))

theorem inside (x : Plane) : (first x - second x)^2 = 2*(x 0)^2 := by
  unfold first second
  linear_combination (x 0 ^ 2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem sides (x : Plane) :
    (first x-third x)^2 + (second x-third x)^2 = (x 0)^2 + 3*(x 1)^2 := by
  unfold first second third
  linear_combination (x 0 ^ 2/2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)) +
    (x 1 ^ 2/2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6))

theorem potential_apply (k : ℝ) (x : Plane) :
    potential k x = (11:ℝ)/2*(x 0)^2 + k^2/2*(x 1)^2 -
      5*Real.sqrt (2*(x 0)^2+1) := by
  have hj : spring.r x = Real.sqrt (2 * (x 0)^2 + 1) := by rw [Bond.r,J_sq]; simp [spring]
  rw [potential,energy,quadratic,base_apply,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,b_read,mass_norm]
  simp only [sites,Finset.sum_singleton,singleEdge,Bond.energy,J_sq,hj]
  change _ + (4/2*(2*(x 0)^2) - 4*(5/4)*Real.sqrt (2*(x 0)^2+1)) = _
  ring

end Triangle

assert_kernel_only Triangle.center
assert_kernel_only Triangle.mass_norm
assert_kernel_only Triangle.isometry
assert_kernel_only Triangle.inside
assert_kernel_only Triangle.sides
assert_kernel_only Triangle.potential_apply

end TetraStereo.Engine.RingSaddle.Passage
end
