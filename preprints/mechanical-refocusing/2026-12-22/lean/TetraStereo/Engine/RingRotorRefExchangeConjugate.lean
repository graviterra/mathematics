import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExchangeFlip

/-!
# The linear half-period map exchanges the full nonlinear flows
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


open Half

theorem step_motion {q v : ℝ → Positions 4 Y} (hq : Motion (force c) q v) :
    Motion (force (-c)) (fun t => Half.flip Y (q t) + π • mean Y (v t))
      (fun t => Half.flip Y (v t)) := by
  constructor
  · intro t
    have hx := (Half.flip Y).hasFDerivAt.comp_hasDerivAt t (hq.position t)
    have hy := ((π • mean Y).hasFDerivAt.comp_hasDerivAt t (hq.velocity t))
    rw [ContinuousLinearMap.smul_apply,mean_zero,smul_zero] at hy
    simpa only [add_zero,Function.comp_def,ContinuousLinearMap.smul_apply] using hx.add hy
  · intro t
    rw [reflected]
    exact (Half.flip Y).hasFDerivAt.comp_hasDerivAt t (hq.velocity t)

/-- Translation at constant mean velocity is included. There is no
restriction to a stationary centre of mass. -/
theorem conjugate (c : ZMod 4) (t : ℝ) (z : Positions 4 Y × Positions 4 Y) :
    (spec (-c)).atTime t (step Y z) = step Y ((spec c).atTime t z) := by
  have m := step_motion ((spec c).run z)
  have hs := (spec (-c)).actual (regular _) m t
  rw [(spec c).start] at hs
  exact hs

end MassCycle.Square.Exchange

assert_kernel_only MassCycle.Square.Exchange.step_motion
assert_kernel_only MassCycle.Square.Exchange.conjugate

end TetraStereo.Engine.RingSaddle.Passage
end
