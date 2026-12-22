import TetraStereo.Gaussian.MatrixSlotsOperation

/-!
# Graviterra — partial transport and a second disjoint copy of selected rows
-/

noncomputable section
namespace Graviterra.ProbabilityMask

open MatrixSlots
variable {V : Type} [DecidableEq V] {A B : Finset V}

def move (e : A ≃ B) : Mask V := fun x => if h : x ∈ A then some (e ⟨x,h⟩).val else none

theorem follow (e : A ≃ B) (x : V) :
    ((move e x).bind (fun y => if y ∈ B then some y else none)).bind (move e.symm) =
      if x ∈ A then some x else none := by
  by_cases h : x ∈ A
  · have b := (e ⟨x,h⟩).property
    simp [move,h,b]
  simp [move,h]

omit [DecidableEq V] in
theorem match_card (h : A.card = B.card) : Nonempty (A ≃ B) :=
  ⟨Fintype.equivOfCardEq (by simpa using h)⟩

theorem duplicate [Fintype V] (h : A.card ≤ Aᶜ.card) :
    ∃ B, Disjoint A B ∧ A.card = B.card := by
  obtain ⟨B,hb,c⟩ := Finset.exists_subset_card_eq h
  exact ⟨B,Finset.disjoint_left.mpr fun x a b => Finset.mem_compl.mp (hb b) a,c.symm⟩

#print axioms move
#print axioms follow
#print axioms match_card
#print axioms duplicate

end Graviterra.ProbabilityMask
end
