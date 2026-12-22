import TetraStereo.Gaussian.MatrixCutsSlices

/-!
# Graviterra — finite boundary control for all prefix operators

Changing the first N slots costs at most the existing strip of
width 3N times the score gap. Use the ordered pair of words only to
establish this bound. Their common suffix identifies the slice.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

variable {N m : ℕ}

theorem changes (p q : Word N) (t : Word m) :
    (changed (Fin.append p t) (Fin.append q t)).card ≤ N := by
  let s := Finset.univ.image (Fin.castAdd m : Fin N → Fin (N+m))
  have sub : changed (Fin.append p t) (Fin.append q t) ⊆ s := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j _
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · intro j h
      exact ((Finset.mem_filter.mp h).2 (by simp)).elim
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem MatrixAt.safe {h : N ≤ m} {A : AddMonoid.End (Stage N m)} (a : MatrixAt h A)
    (F : Adapted N m) {x y : Stage N m} (hx : x ∈ F.upper) (hy : y ∈ F.upper)
    (e : F.record x = F.record y) : A (x-y) ∈ F.upper := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  intro w hw
  obtain ⟨⟨p,t⟩,rfl⟩ := (Fin.appendEquiv (α := Site) N k).surjective w
  change F.coords (N+k) (A (x-y)) (Fin.append p t) = 0
  change F.score.value (Fin.append p t) < F.threshold at hw
  refine (slice_zero F.toFrame (A (x-y)) t).mpr ?_ p
  apply a.block.zero F.toFrame (x-y) t
  apply (slice_zero F.toFrame (x-y) t).mp
  intro q
  have hv := F.score.value_le _ _ (changes p q t)
  exact F.safe_input hx hy e (hv.trans_lt (add_lt_add_left hw _))

#print axioms changes
#print axioms MatrixAt.safe

end Graviterra.MatrixCuts
