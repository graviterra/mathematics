import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFourSetup

/-!
# A stationary four-cycle with distinct collinear sites
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Refocus MassCycle
open scoped InnerProductSpace Real
open Real (sin cos)
namespace FourSites


theorem distinct : Function.Injective pos := by
  intro i j
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  have hf : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases he with rfl|rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) [pos]

theorem tension (i : ZMod 4) :
    (bonds i).pull (J i pos) = (1/2 : ℝ) := by
  have h : Real.sqrt 25 = 5 := by
    norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases he with rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) [Stretch.pull,bonds,pos,edge_apply,J,scale,unit,Stretch.radius,Real.norm_eq_abs]
  all_goals norm_num [h]

theorem balanced : Stretch.force J bonds pos = 0 := by
  ext i
  rw [Stretch.force,assembled,J,vertex_force]
  change scale unit i • ((bonds i).pull (J i pos) - (bonds (i-1)).pull (J (i-1) pos)) = 0
  rw [tension,tension,sub_self,smul_zero]

end FourSites

assert_kernel_only FourSites.distinct
assert_kernel_only FourSites.tension
assert_kernel_only FourSites.balanced

end TetraStereo.Engine.RingSaddle.Passage
end
