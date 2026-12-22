import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriSetup
import TetraStereo.Engine.RingRotorRefSwap
import Mathlib.Tactic.Module

/-!
# Replacing the third by the fifth half-turn on the same ring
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


theorem sine3 : sin (3*π) = 0 := by simpa using Real.sin_nat_mul_pi 3
theorem sine5 : sin (5*π) = 0 := by simpa using Real.sin_nat_mul_pi 5
theorem cosine3 : cos (3*π) = -1 := by
  have ht := Real.cos_nat_mul_pi 3
  norm_num at ht
  exact ht
theorem cosine5 : cos (5*π) = -1 := by
  have ht := Real.cos_nat_mul_pi 5
  norm_num at ht
  exact ht

theorem base_b (k : ℝ) : base k b = (-(k^2)) • b := by
  have h : b 1 = 1 := by simp [b]
  rw [base_apply,h,mul_one,← add_smul]
  ring_nf

theorem resonant {k : ℝ} (hp : 0 < k) (hs : sin (k*π) = 0) :
    Resonance (base k + detector sites singleEdge) (detector sites singleEdge) {π} b k := by
  have h : detector sites singleEdge b = 0 := (dark_iff b).2 (by simp [b])
  exact ⟨by rw [b_read]; simp [b],h,hp,by rw [ContinuousLinearMap.add_apply,h,add_zero,base_b],
    by simpa using hs⟩

theorem change (i j : ℝ) (x : Plane) :
    force j x = force i x + ((i^2-j^2)*⟪b,x⟫_ℝ) • b := by
  rw [b_read]
  simp only [force,mixed,base_apply]
  module

theorem swap :
    (spec 3).complete.atTime π = (spec 5).complete.atTime π :=
  replace_phase ((spec 3).axis _ _ (resonant (by norm_num) sine3))
    ((spec 5).axis _ _ (resonant (by norm_num) sine5)) _ _ (spec 5).regular
    (change _ _) sine3 sine5 (cosine3.trans cosine5.symm)

theorem hidden : force 3 ≠ force 5 ∧ observation (force 3) {π} = observation (force 5) {π} := by
  constructor
  · intro he
    have hb := change 3 5 b
    rw [← he,eq_comm,add_eq_left,b_read] at hb
    norm_num [b] at hb
  · rw [observation,observation,phase_travel (spec 3).complete (spec 5).complete
      (spec 3).regular (spec 5).regular (L := {π}) (by simpa using swap)]

end Triangle

assert_kernel_only Triangle.sine3
assert_kernel_only Triangle.sine5
assert_kernel_only Triangle.cosine3
assert_kernel_only Triangle.cosine5
assert_kernel_only Triangle.base_b
assert_kernel_only Triangle.resonant
assert_kernel_only Triangle.change
assert_kernel_only Triangle.swap
assert_kernel_only Triangle.hidden

end TetraStereo.Engine.RingSaddle.Passage
end
