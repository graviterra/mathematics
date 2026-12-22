import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriGeometry
import TetraStereo.Engine.RingRotorRefTriPhase

/-!
# A change of parameters on the same three edges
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


/-- One soft positive-rest edge 12 and two at zero rest. The term
independent of the coordinates in the softened spring is subtracted. -/
def ringEnergy (κ ℓ c : ℝ) (x : Plane) :=
  κ/2*(first x-second x)^2 - κ*ℓ*Real.sqrt ((first x-second x)^2+1) +
    c/2*((first x-third x)^2 + (second x-third x)^2)

theorem ring3 : ringEnergy 4 (5/4) 3 = potential 3 := by
  ext x
  rw [potential_apply,ringEnergy,inside,sides]
  ring

theorem ring5 : ringEnergy (4/3) (15/4) (25/3) = potential 5 := by
  ext x
  rw [potential_apply,ringEnergy,inside,sides]
  ring

theorem same_graph :
    Work (force 3) (ringEnergy 4 (5/4) 3) ∧
    Work (force 5) (ringEnergy (4/3) (15/4) (25/3)) ∧
    force 3 ≠ force 5 ∧
    (spec 3).complete.atTime π = (spec 5).complete.atTime π ∧
    observation (force 3) {π} = observation (force 5) {π} := by
  rw [ring3,ring5]
  exact ⟨(spec 3).work,(spec 5).work,hidden.1,swap,hidden.2⟩

theorem vary (k : ℝ) (y : Plane) : force 3 y - force k y = ((k^2-9)*y 1) • b := by
  rw [change k 3,b_read,add_sub_cancel_left]
  norm_num

end Triangle

assert_kernel_only Triangle.ring3
assert_kernel_only Triangle.ring5
assert_kernel_only Triangle.same_graph
assert_kernel_only Triangle.vary

end TetraStereo.Engine.RingSaddle.Passage
end
