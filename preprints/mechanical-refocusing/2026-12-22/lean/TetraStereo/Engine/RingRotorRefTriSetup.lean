import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCutoff

/-!
# A triangle with two distinct internal clocks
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


/-- The two mass-normalized internal coordinates of three equal collinear sites. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def a : Plane := EuclideanSpace.single 0 1
def b : Plane := EuclideanSpace.single 1 1

theorem a_read (x : Plane) : ⟪a,x⟫_ℝ = x 0 := by simp [a,EuclideanSpace.inner_single_left]
theorem b_read (x : Plane) : ⟪b,x⟫_ℝ = x 1 := by simp [b,EuclideanSpace.inner_single_left]

theorem split_coord (x : Plane) : x = x 0 • a + x 1 • b := by
  ext i
  fin_cases i <;> simp [a,b]

def spring : Bond Plane ℝ where
  J := Real.sqrt 2 • innerSL ℝ a
  k := 4
  rest := 5/4
  a := 1
  hk := by norm_num
  hr := by norm_num
  ha := by norm_num

def singleEdge (_ : Unit) := spring
def sites : Finset Unit := {()}

def base (k : ℝ) : Plane →L[ℝ] Plane :=
  (-3:ℝ) • ContinuousLinearMap.id ℝ Plane +
    (3-k^2) • (innerSL ℝ b).smulRight b

def force (k : ℝ) := mixed sites singleEdge (base k)
def potential (k : ℝ) := energy sites singleEdge (base k)

theorem base_apply (k : ℝ) (x : Plane) :
    base k x = (-3:ℝ) • x + ((3-k^2)*x 1) • b := by
  simp [base,b_read,smul_smul]

theorem base_self (k : ℝ) : (base k).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪base k x,y⟫_ℝ = ⟪x,base k y⟫_ℝ
  simp only [base_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm b x,b_read]
  ring

theorem spec (k : ℝ) :
    Split (force k) (potential k) (base k + detector sites singleEdge)
      (detector sites singleEdge) := mixed_split sites singleEdge (base k) (base_self k)

theorem J_apply (x : Plane) : spring.J x = Real.sqrt 2 * x 0 := by
  simp [spring,a_read]

theorem J_sq (x : Plane) : ‖spring.J x‖^2 = 2*(x 0)^2 := by
  rw [J_apply,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem dark_iff (d : Plane) : detector sites singleEdge d = 0 ↔ d 0 = 0 := by
  rw [detector_iff]
  simp [sites,singleEdge,J_apply,show Real.sqrt 2 ≠ 0 by positivity]

end Triangle

assert_kernel_only Triangle.a_read
assert_kernel_only Triangle.b_read
assert_kernel_only Triangle.split_coord
assert_kernel_only Triangle.base_apply
assert_kernel_only Triangle.base_self
assert_kernel_only Triangle.spec
assert_kernel_only Triangle.J_apply
assert_kernel_only Triangle.J_sq
assert_kernel_only Triangle.dark_iff

end TetraStereo.Engine.RingSaddle.Passage
end
