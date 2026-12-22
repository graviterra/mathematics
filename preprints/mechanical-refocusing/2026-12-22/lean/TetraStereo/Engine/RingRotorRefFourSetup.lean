import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRing

/-!
# An active four-cycle with a genuine ambiguity outside the edge model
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


abbrev Line := Positions 4 ℝ
def unit (_ : ZMod 4) := (1 : ℝ)
def J := edge ℝ (scale unit)
def bonds (i : ZMod 4) : Stretch :=
  if i = 0 then ⟨5/6,6,4,by norm_num,by norm_num,by norm_num⟩
  else ⟨1/2,0,1,by norm_num,le_rfl,by norm_num⟩

def mode : Line := WithLp.toLp 2 fun i => if i=0 ∨ i=1 then 1 else -1
def pos : Line := WithLp.toLp 2 fun i => if i=0 then 3 else if i=1 then 0 else if i=2 then 1 else 2

theorem mode_ne : mode ≠ 0 := by
  intro e
  have h := congrArg (fun x : Line => x 0) e
  simp [mode] at h

theorem inactive : Stretch.test J bonds mode = 0 := by
  rw [Stretch.test_iff]
  intro i hi
  by_cases h : i = 0
  · subst i
    simp [J,edge_apply,scale,unit,mode]
  · simp [bonds,h] at hi

theorem mode_eq : Stretch.stiffness J bonds mode = -mode := by
  ext i
  rw [Stretch.stiffness,linearBonds_apply,assembled,J,vertex_force]
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases he with rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) [bonds,mode,edge_apply,scale,unit]
  all_goals norm_num

end FourSites

assert_kernel_only FourSites.mode_ne
assert_kernel_only FourSites.inactive
assert_kernel_only FourSites.mode_eq

end TetraStereo.Engine.RingSaddle.Passage
end
