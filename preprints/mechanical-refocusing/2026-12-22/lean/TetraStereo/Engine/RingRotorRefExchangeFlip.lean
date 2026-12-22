import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExchangeSetup
import TetraStereo.Engine.RingRotorRefHalf

/-!
# Reflection swaps the nonlinear bonds and preserves the mean force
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

def load (c : ZMod 4) (x : Positions 4 Y) (i : ZMod 4) :=
  (laws c i).pull (x i - x (i+1))

theorem apply_force (c : ZMod 4) (x : Positions 4 Y) (i : ZMod 4) :
    force c x i = load c x i - load c x (i-1) := by
  unfold force Stretch.force assembled
  rw [vertex_force]
  simp only [J,edge_apply,scale,Real.sqrt_one,inv_one,one_smul,load]

theorem mean_zero (c : ZMod 4) (x : Positions 4 Y) :
    mean Y (force c x) = 0 := by
  have hi : (0:ZMod 4)-1 = 3 ∧ (1:ZMod 4)-1 = 0 ∧ (2:ZMod 4)-1 = 1 ∧
      (3:ZMod 4)-1 = 2 := by decide
  have hz : force c x 0 + force c x 1 + force c x 2 + force c x 3 = 0 := by
    simp only [apply_force,hi]
    abel
  apply PiLp.ext
  intro i
  rw [mean_apply,hz,smul_zero]
  rfl

omit [FiniteDimensional ℝ Y] in
theorem load_reflected (c : ZMod 4) (x p : Positions 4 Y) (i : ZMod 4) :
    load (-c) (flip Y x + π • mean Y p) i = -load c x (-i) := by
  have hl : laws (-c) i = laws c (-i) := by simpa using laws_neg c (-i)
  have eq : (flip Y x + π • mean Y p) i - (flip Y x + π • mean Y p) (i+1) =
      -(x (-i) - x (-i+1)) := by
    simp only [PiLp.add_apply,PiLp.smul_apply,flip_apply,mean_apply,
      show 1 - (i+1) = -i by abel,show 1-i = -i+1 by abel]
    abel
  rw [load,load,eq,hl]
  simp only [Stretch.pull,Stretch.radius,smul_neg,norm_neg]
  abel

theorem reflected (c : ZMod 4) (x p : Positions 4 Y) :
    force (-c) (flip Y x + π • mean Y p) = flip Y (force c x) := by
  apply PiLp.ext
  intro i
  rw [flip_apply,apply_force,apply_force,load_reflected,load_reflected,
    show -(i-1) = 1-i by abel,show 1-i-1 = -i by abel]
  abel

theorem stationary (c : ZMod 4) : force (Y := Y) c 0 = 0 := by
  rw [representation,zero_mixed]

end MassCycle.Square.Exchange

assert_kernel_only MassCycle.Square.Exchange.apply_force
assert_kernel_only MassCycle.Square.Exchange.mean_zero
assert_kernel_only MassCycle.Square.Exchange.load_reflected
assert_kernel_only MassCycle.Square.Exchange.reflected
assert_kernel_only MassCycle.Square.Exchange.stationary

end TetraStereo.Engine.RingSaddle.Passage
end
