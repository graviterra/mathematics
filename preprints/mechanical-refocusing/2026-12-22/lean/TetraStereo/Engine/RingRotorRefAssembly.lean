import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStretch
import TetraStereo.Engine.RingRotorRefNetworkJet

/-!
# Split structure for arbitrary patterns of positive rest parameters
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ι] {J : ι → X →L[ℝ] Y} {a i : ι} {k : ι → ℝ} {T : X →L[ℝ] X}
    {W : Submodule ℝ X} {z : Y}


namespace Stretch
variable (J : ι → X →L[ℝ] Y) (p : ι → Stretch)

theorem assembly :
    force J p = mixed (active p) (bond J p) (linearBonds J (passive p)) := by
  funext x
  rw [force,mixed,linearBonds_apply,Finset.sum_apply,active,Finset.sum_filter]
  unfold assembled
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 < (p i).rest
  · simp [pull,passive,h,map_smul,bond,Bond.force,Bond.r,Bond.linear,radius]
  · have he := le_antisymm (le_of_not_gt h) (p i).hr
    simp [pull,passive,he]

theorem split : Split (force J p) (energy J p) (stiffness J p) (test J p) := by
  rw [assembly,← linear]
  exact mixed_split _ _ _ (linearBonds_symm _ _)

theorem smooth : AnalyticOnNhd ℝ (force J p) univ := by
  rw [assembly]
  exact mixed_analytic _ _ _

end Stretch

assert_kernel_only Stretch.assembly
assert_kernel_only Stretch.split
assert_kernel_only Stretch.smooth

end TetraStereo.Engine.RingSaddle.Passage
end
