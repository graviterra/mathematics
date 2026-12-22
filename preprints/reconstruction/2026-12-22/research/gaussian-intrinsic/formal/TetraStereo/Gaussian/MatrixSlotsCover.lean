import TetraStereo.Gaussian.MatrixSlotsStage
import TetraStereo.Gaussian.MatrixSlotsGrid
import Mathlib.Algebra.BigOperators.Pi

/-!
# Graviterra — the exact finite diagonal sum

For any represented matrix size, adding the omitted projection to
the sum of the uncorrected diagonal rows gives the identity on the
actual tensor module, before passing to the arithmetic quotient.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear
variable {N m : ℕ} (h : N ≤ m) (r : ℕ) (a : Branch) (k : ℕ)

theorem cover (hk : k < r) :
    (∑ i, slotMap h (token N r a k i i)) +
      slotMap h (fun p => if p ∈ spill N r then some p else none) = 1 := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  rw [AddMonoidHom.add_apply,AddMonoidHom.finset_sum_apply,map_add,map_sum]
  funext p
  rw [Pi.add_apply,Finset.sum_apply]
  change (∑ i, group h (slotMap h (token N r a k i i) x) p) +
    group h (slotMap h (fun q => if q ∈ spill N r then some q else none) x) p =
    group h x p
  simp only [group_slotMap,Mask.apply]
  have e := token_cover N r a k hk (group h x) p
  split <;> rename_i hp
  · rw [if_pos hp] at e
    exact e
  rw [if_neg hp] at e
  exact e

#print axioms cover

end Graviterra.MatrixSlots
