import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeFlow
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Finite invariant regions for recurrence
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

/-- An open total energy sublevel in mass-weighted phase coordinates. -/
def shell (U : X → ℝ) (B : ℝ) := {z : X × X | kinetic z.2 + U z.1 < B}

theorem Work.open_shell (hu : Work F U) (B : ℝ) : IsOpen (shell U B) :=
  isOpen_lt ((show Continuous (fun z : X × X => kinetic z.2) by
    unfold kinetic; fun_prop).add (hu.diff.continuous.comp continuous_fst)) continuous_const

theorem Complete.energy (hc : Complete F) (hu : Work F U) (b : ℝ) (z : X × X) :
    kinetic (hc.atTime b z).2 + U (hc.atTime b z).1 = kinetic z.2 + U z.1 := by
  simpa only [atTime,start] using (hc.run z).energy hu 0 b

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

open scoped ENNReal

def Confined (U : X → ℝ) := ∀ B : ℝ, volume (shell U B) ≠ ∞

theorem Complete.preserves (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (B b : ℝ) :
    MeasurePreserving (hc.atTime b) (volume.restrict (shell U B))
      (volume.restrict (shell U B)) := by
  have he : hc.atTime b ⁻¹' shell U B = shell U B := by
    ext z
    simp only [mem_preimage,shell,mem_setOf_eq,hc.energy hu]
  have h := (hc.phase_volume hf b).restrict_preimage (hu.open_shell B).measurableSet
  rwa [he] at h

theorem Confined.finite (hu : Confined U) (B : ℝ) :
    IsFiniteMeasure (volume.restrict (shell U B)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (hu B).lt_top⟩


assert_kernel_only Work.open_shell
assert_kernel_only Complete.energy
assert_kernel_only Complete.preserves
assert_kernel_only Confined.finite

end TetraStereo.Engine.RingSaddle.Passage
end
