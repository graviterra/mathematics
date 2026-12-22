import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriMode
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Computing the first nonlinear coefficient for the bright coordinate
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


theorem sine_fourth :
    (∫ t in (0:ℝ)..π, sin t ^ 4) = 3*π/8 := by
  have e := integral_sin_pow (a := 0) (b := π) 2
  norm_num [integral_sin_sq] at e
  rw [e]
  ring

theorem signal_point (t : ℝ) :
    ⟪sin t • a,cubicPart sites singleEdge 0 (sin t • a)⟫_ℝ = 10*sin t ^ 4 := by
  have h : (sin t • a) 0 = sin t := by simp [a]
  have hs : ‖spring.J (sin t • a)‖ ^ 4 = 4 * sin t ^ 4 := by
    rw [show (4:ℕ) = 2*2 by rfl,pow_mul,J_sq,h]
    ring
  simp only [network_quartic,sites,Finset.sum_singleton,singleEdge,hs]
  change ((4:ℝ)*(5/4)/(2*1^3))*(4*sin t^4) = _
  ring

theorem signal :
    (∫ t in (0:ℝ)..π, ⟪sin t • a,cubicPart sites singleEdge 0 (sin t • a)⟫_ℝ) =
      15*π/4 := by
  simp only [signal_point,intervalIntegral.integral_const_mul,sine_fourth]
  ring

end Triangle

assert_kernel_only Triangle.sine_fourth
assert_kernel_only Triangle.signal_point
assert_kernel_only Triangle.signal

end TetraStereo.Engine.RingSaddle.Passage
end
