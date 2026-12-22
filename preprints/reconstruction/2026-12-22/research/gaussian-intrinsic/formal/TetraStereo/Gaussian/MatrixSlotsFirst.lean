import TetraStereo.Gaussian.MatrixSlotsOperation
import TetraStereo.Gaussian.MatrixCutsPrefix

/-!
# Graviterra — the source mask is independent of the tail

The coarser decision on N first bits can be evaluated using the
prefix of N whole exterior symbols. All remaining slots are copied
unchanged. This is the hypothesis needed for cut transport.
-/

noncomputable section
namespace Graviterra.MatrixSlots
open Shear

theorem first {N m : ℕ} (h : N ≤ m) (f : Mask (Bits N)) :
    MatrixCuts.FirstAt h (slotMap h f) := by
  refine ⟨fun w => (f (fun i => (w i).1)).map (fun b i => (b i,(w i).2)),?_⟩
  intro x w
  rw [read_slotMap]
  simp only
  unfold headBits
  cases e : f (fun i => (w (Fin.castLE h i)).1) <;> rfl

theorem first_single (f : Family) (n : ℕ) (h : depth n ≤ slots n) :
    MatrixCuts.FirstAt h (single f n) := first h (f n)

#print axioms first
#print axioms first_single

end Graviterra.MatrixSlots
