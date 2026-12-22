import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumePointwise
import TetraStereo.Engine.RingRotorVolumeLimit
import Mathlib.MeasureTheory.Group.Prod

/-!
# Kicks and drifts preserve phase volume
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Shear

open Set Filter
open scoped Topology


open MeasureTheory
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {F : X → X}


/-- Translation of velocity depending on position. -/
def kick (A : X → X) (p : X × X) := (p.1,A p.1 + p.2)

theorem kick_preserves {A : X → X} (h : Measurable A) :
    MeasurePreserving (kick A) volume volume := by
  have hm : Measurable (kick A) := by unfold kick; fun_prop
  refine ⟨hm,?_⟩
  ext1 S hs
  rw [Measure.map_apply hm hs]
  change (volume.prod volume) _ = (volume.prod volume) S
  rw [Measure.prod_apply (hm hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  have hr := congrArg (fun μ : Measure X => μ (Prod.mk x ⁻¹' S))
    (map_add_left_eq_self volume (A x))
  dsimp only at hr
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)] at hr
  exact hr

def update (F : X → X) (b : ℝ) (p : X × X) : X × X :=
  let v := b • F p.1 + p.2
  (b • v + p.1,v)

theorem update_preserves (hf : Measurable F) (b : ℝ) :
    MeasurePreserving (update F b) volume volume := by
  have hm : MeasurePreserving (Prod.swap : X × X → X × X) volume volume :=
    Measure.measurePreserving_swap
  exact hm.comp ((kick_preserves (show Measurable (b • · : X → X) by fun_prop)).comp
    (hm.comp (kick_preserves (show Measurable (fun x => b • F x) by fun_prop))))

def field (F : X → X) (b : ℝ) (p : X × X) := b • Flight.field F p
def extra (F : X → X) (b : ℝ) (p : X × X) := (b^2 • F p.1,(0 : X))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem split (F : X → X) (b h : ℝ) :
    step (field F b) (extra F b) h = update F (h*b) := by
  funext p
  apply Prod.ext
  · change p.1 + h • b • p.2 + h^2 • b^2 • F p.1 =
      (h*b) • ((h*b) • F p.1 + p.2) + p.1
    module
  · change p.2 + h • b • F p.1 + h^2 • (0:X) = (h*b) • F p.1 + p.2
    module


assert_kernel_only kick_preserves
assert_kernel_only update_preserves
assert_kernel_only split

end TetraStereo.Engine.RingSaddle.Passage.Shear
end
