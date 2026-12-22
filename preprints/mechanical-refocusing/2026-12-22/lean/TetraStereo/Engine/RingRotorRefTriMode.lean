import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriPhase

/-!
# The nonlinear direction also refocuses at linear order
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


def tangent (k : ℝ) := nearMatrix sites singleEdge (base k)

theorem adjoint_a : spring.J.adjoint (spring.J a) = (2:ℝ) • a := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,J_apply,J_apply,a_read]
  have h : a 0 = 1 := by simp [a]
  rw [h,mul_one]
  change Real.sqrt 2 * x 0 * Real.sqrt 2 = 2 * x 0
  linear_combination (x 0) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem tangent_a (k : ℝ) : tangent k a = -a := by
  have he : a 1 = 0 := by simp [a]
  simp only [tangent,nearMatrix,sites,singleEdge,Finset.sum_singleton,
    ContinuousLinearMap.add_apply,base_apply,he,mul_zero,zero_smul,add_zero,Bond.near,
    Bond.linear,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,adjoint_a]
  change (-3:ℝ) • a + ((-4:ℝ) • ((2:ℝ) • a) + ((4:ℝ)*(5/4)/1) • ((2:ℝ) • a)) = -a
  module

theorem tangent_b (k : ℝ) : tangent k b = (-(k^2)) • b := by
  have he : spring.J b = 0 := by simp [J_apply,b]
  simp [tangent,nearMatrix,sites,singleEdge,base_b,Bond.near,Bond.linear,he]

theorem probe (k : ℝ) :
    Motion (tangent k) (fun t => sin t • a) (fun t => cos t • a) := by
  constructor
  · exact fun t => (Real.hasDerivAt_sin t).smul_const a
  · intro t
    rw [map_smul,tangent_a,smul_neg,← neg_smul]
    exact (Real.hasDerivAt_cos t).smul_const a

end Triangle

assert_kernel_only Triangle.adjoint_a
assert_kernel_only Triangle.tangent_a
assert_kernel_only Triangle.tangent_b
assert_kernel_only Triangle.probe

end TetraStereo.Engine.RingSaddle.Passage
end
