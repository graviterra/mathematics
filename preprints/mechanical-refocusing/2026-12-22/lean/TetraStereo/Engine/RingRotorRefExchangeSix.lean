import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExchangeNear
import TetraStereo.Engine.RingRotorRefExchangeConjugate
import TetraStereo.Engine.RingRotorRefSquareJet

/-!
# Complete cancellation through degree six on the labelled four-cycle
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

namespace MassCycle.Square.Exchange
open Real Refocus
open scoped InnerProductSpace
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x y p : Positions 4 Y} {i c : ZMod 4}


open Half Asymptotics

theorem half_linear (c : ZMod 4) :
    (fun z => (spec c).atTime π z - step Y z) =O[𝓝 0] fun z => ‖z‖^3 := by
  have hz : field (Y := Y) pythagorean 0 = 0 := by rw [← near_field,map_zero]
  have e := (spec c).atTime_sub_isBigO (complete pythagorean) (regular c)
    (Square.regular _) (stationary c) hz (third_order c) pi_pos.le
  rwa [phase] at e

theorem half_match (c d : ZMod 4) :
    (fun z => (spec (Y := Y) c).atTime π z - (spec d).atTime π z)
      =O[𝓝 0] fun z => ‖z‖^5 :=
  (spec c).atTime_sub_isBigO (spec d) (regular c) (regular d)
    (stationary c) (stationary d) (fifth_order c d) pi_pos.le

theorem double_phase (c : ZMod 4) :
    (spec (Y := Y) c).atTime (2*π) = (spec c).atTime π ∘ (spec c).atTime π := by
  funext z
  rw [two_mul,Complete.at_add _ (regular c)]
  rfl

/-- Every mixed derivative, with all four positions and velocities
independent, agrees. No change of labels is applied to either jet. -/
theorem six (c : ZMod 4) :
    ∀ i ≤ 6, iteratedFDeriv ℝ i ((spec (Y := Y) c).atTime (2*π)) 0 =
      iteratedFDeriv ℝ i ((spec (-c)).atTime (2*π)) 0 := by
  rw [double_phase,double_phase]
  have a := (spec (Y := Y) c).analytic_atTime (analytic c) π
  have b := (spec (Y := Y) (-c)).analytic_atTime (analytic (-c)) π
  exact square_jet_six a b (S := step Y) (by simpa using conjugate (Y := Y) (-c) π)
    (conjugate c π) (half_linear c) (half_linear (-c)) (half_match c (-c))

end MassCycle.Square.Exchange

assert_kernel_only MassCycle.Square.Exchange.half_linear
assert_kernel_only MassCycle.Square.Exchange.half_match
assert_kernel_only MassCycle.Square.Exchange.double_phase
assert_kernel_only MassCycle.Square.Exchange.six

end TetraStereo.Engine.RingSaddle.Passage
end
