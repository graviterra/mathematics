import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExchangeSetup
import TetraStereo.Engine.RingRotorRefGronwallMixed

/-!
# The two nonlinear square forces agree through degree four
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


open Asymptotics

omit [FiniteDimensional ℝ Y] in
theorem amplitude (c i : ZMod 4) :
    (spring (Y := Y) c i).k * (spring (Y := Y) c i).rest = a c i ^ 3 := by
  simp only [spring,Stretch.bond,if_pos (active c i)]
  change k c i * (a c i^3 / k c i) = _
  exact mul_div_cancel₀ _ (k_pos _ _).ne'

theorem linear_part (c i : ZMod 4) :
    (spring (Y := Y) c i).near =
      (-w i) • ((J Y i).adjoint.comp (J Y i)) := by
  rw [Bond.near,Bond.linear,amplitude]
  change (-(k c i)) • ((J Y i).adjoint.comp (J Y i)) +
    (a c i^3 / a c i) • ((J Y i).adjoint.comp (J Y i)) = _
  rw [← add_smul]
  congr 1
  have ha := a_pos c i
  unfold k
  field_simp
  ring

theorem near_eq (c : ZMod 4) :
    nearMatrix Finset.univ (spring (Y := Y) c) 0 = linearBonds (J Y) w := by
  simp only [nearMatrix,linear_part,zero_add,linearBonds]

theorem near_field :
    (linearBonds (J Y) w : Positions 4 Y → Positions 4 Y) = field pythagorean := by
  funext x
  rw [linearBonds_apply,field,Stretch.force]
  simp [assembled,w,bonds,Stretch.pull,J]

omit [FiniteDimensional ℝ Y] in
theorem third_weight (c i : ZMod 4) :
    (spring (Y := Y) c i).thirdWeight = 1/2 := by
  rw [Bond.thirdWeight,amplitude]
  change a c i^3/(2*a c i^3) = _
  have ha := a_pos c i
  field_simp

theorem same_three (c d : ZMod 4) (x : Positions 4 Y) :
    cubicPart Finset.univ (spring c) 0 x = cubicPart Finset.univ (spring d) 0 x := by
  apply ext_inner_right ℝ
  intro y
  simp only [cubicPart,sum_inner,Bond.paired_three,third_weight]
  rfl

theorem fifth_order (c d : ZMod 4) :
    (fun x => force (Y := Y) c x - force d x) =O[𝓝 0] fun x => ‖x‖^5 := by
  rw [representation,representation]
  exact mixed_sub_isBigO_five ((near_eq c).trans (near_eq d).symm) (same_three c d)

theorem third_order (c : ZMod 4) :
    (fun x => force (Y := Y) c x - field pythagorean x) =O[𝓝 0] fun x => ‖x‖^3 := by
  have e := mixed_sub_isBigO_three Finset.univ (spring (Y := Y) c) 0
  rw [near_eq,near_field] at e
  rwa [representation]

end MassCycle.Square.Exchange

assert_kernel_only MassCycle.Square.Exchange.amplitude
assert_kernel_only MassCycle.Square.Exchange.linear_part
assert_kernel_only MassCycle.Square.Exchange.near_eq
assert_kernel_only MassCycle.Square.Exchange.near_field
assert_kernel_only MassCycle.Square.Exchange.third_weight
assert_kernel_only MassCycle.Square.Exchange.same_three
assert_kernel_only MassCycle.Square.Exchange.fifth_order
assert_kernel_only MassCycle.Square.Exchange.third_order

end TetraStereo.Engine.RingSaddle.Passage
end
