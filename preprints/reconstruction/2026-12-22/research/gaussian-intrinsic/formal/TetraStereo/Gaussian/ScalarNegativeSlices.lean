import TetraStereo.Gaussian.ScalarCycleRank

/-!
# Graviterra — independent ranks for possibly unequal copies

Stability under masks alone is enough to sum the component ranks.
Unlike the symmetric-copy calculation, the component labels here
need not agree. Their images under broadcast may be compared in the
same ambient space.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Function Set Hat Shear ScalarTerms ScalarTable
variable {I J : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype J]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {P : Set (J → V I u hu)}

def Masked (P : Set (J → V I u hu)) :=
  ∀ s : Finset I, ∀ v ∈ P, mask u hu s ∘ v ∈ P

omit [DecidableEq I] in
theorem diagonal_named (hp : (ambient (model I u hu)).alg.has P) (i : I) :
    (ambient (model I u hu)).alg.has (diagonal P i) :=
  image_has (act_has (broadcast_graph u hu i)) hp

omit [Fintype J] in
theorem slice {s : Finset I} {i : I} (hi : i ∉ s) (h : Masked P) :
    act (broadcast u hu i) J '' part (act (mask u hu s) J) (piece P (insert i s)) =
      diagonal P i := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨⟨x,hx,rfl⟩,_⟩,rfl⟩
    exact ⟨_,h _ _ hx,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  let y := act (mask u hu {i}) J v
  have hy : y ∈ P := h _ v hv
  have hm : y ∈ piece P (insert i s) := by
    refine ⟨y,hy,?_⟩
    funext k
    change mask u hu (insert i s) (mask u hu {i} (v k)) = mask u hu {i} (v k)
    have ei : mask u hu {i} (broadcast u hu i (v k)) = mask u hu {i} (v k) := by
      have e := split_insert u hu (v k) (s := ∅) (Finset.notMem_empty i)
      rw [empty,zero_add] at e
      exact e.symm
    rw [split_insert u hu _ hi,disjoint u hu _ hi,zero_add,
      at_mask u hu _ (Finset.mem_singleton_self i),ei]
  refine ⟨y,⟨hm,funext fun _ => disjoint u hu _ hi⟩,?_⟩
  exact funext fun _ => at_mask u hu _ (Finset.mem_singleton_self i)

theorem components (hp : (ambient (model I u hu)).alg.has P) (h : Masked P) :
    rank P = ∑ i, rank (diagonal P i) := by
  have r (s : Finset I) : rank (piece P s) = ∑ i ∈ s, rank (diagonal P i) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : piece P ∅ = {0} := by
        apply Subset.antisymm
        · rintro _ ⟨x,_,rfl⟩
          exact funext fun _ => empty u hu _
        exact singleton_subset_iff.mpr
          ⟨0,(ambient _).zero hp,(act (mask u hu (∅ : Finset I)) J).map_zero⟩
      rw [e,Finset.sum_empty]
      exact (ranks _).empty
    | @insert i s hi ih =>
      have hn : (ambient (model I u hu)).alg.has (piece P (insert i s)) :=
        image_has (act_has (mask_graph u hu _)) hp
      have hm := act_has (J := J) (mask_graph u hu s)
      have q := injection (broadcast_graph u hu i) (part_has hm hn)
        (fun _ hv => reconstruct hi hv)
      rw [slice hi h] at q
      have a := nullity (ranks _) hm hn
      rw [push_mask] at a
      rw [Finset.sum_insert hi,add_comm,← ih]
      exact a.trans (congrArg (_ + ·) q)
  have e : piece P Finset.univ = P := by
    have he : ⇑(act (mask u hu (Finset.univ : Finset I)) J) = id :=
      funext fun _ => funext fun _ => full u hu _
    rw [piece,he,image_id]
  exact (congrArg rank e).symm.trans (r Finset.univ)

#print axioms diagonal_named
#print axioms slice
#print axioms components

end Graviterra.Gaussian.Cycle.Fork
end
