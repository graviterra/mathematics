import TetraStereo.Gaussian.MatrixCutsHats
import TetraStereo.Gaussian.ScalarCatalogue

/-!
# Graviterra — the full prefix matrix algebra preserves the Gaussian diagram

Repeat the same matrix on each frame at a given stage. This commutes
with all selectors. Preservation of the coded cuts then propagates
through the completed diagram. Partial prefix selections suffice
for the individual matrix units.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Hat ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (Gaussian.V I u hu)]
  (T : (n : ℕ) → AddMonoid.End (Core n))

theorem preserve_matrix
    (h : ∀ n h, MatrixAt (N := depth n) (m := slots n) h (T n)) :
    Preserves (Gaussian.observed I u hu)
      (liftEnd (Gaussian.model I u hu) (fun n => repeatFrame I (T n))) := by
  apply ScalarGenerated.keeps (Gaussian.data u hu (Gaussian.codes I)) (has_graph _ _)
  rintro (a|e) v hv
  · exact (frame (Gaussian.codes I a) Unit u hu T h) ⟨v,hv,rfl⟩
  exact (Gaussian.frame_commute u hu e T (v false)).trans (congrArg _ hv)

theorem preserve
    (h : ∀ n h, FirstAt (N := depth n) (m := slots n) h (T n)) :
    Preserves (Gaussian.observed I u hu)
      (liftEnd (Gaussian.model I u hu) (fun n => repeatFrame I (T n))) :=
  preserve_matrix I u hu T fun n h₁ => (h n h₁).matrix

#print axioms preserve_matrix
#print axioms preserve

end Graviterra.MatrixCuts
