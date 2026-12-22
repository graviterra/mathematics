import TetraStereo.Gaussian.ProbabilityMaskEqual

/-!
# Graviterra — every bounded change of multiplicity preserves the vector model

At each step duplicate at most the number of rows already present. A
finite sequence of such changes handles arbitrary bounded ratios, even
if the ratio changes with depth.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter

variable {V : Type} [DecidableEq V] {P Q : Finset V}

theorem split_le (h : Q.card ≤ P.card) :
    ∃ T R, T ∪ R = P ∧ Disjoint T R ∧ T.card = Q.card := by
  obtain ⟨T,ht,e⟩ := Finset.exists_subset_card_eq h
  exact ⟨T,P \ T,Finset.union_sdiff_of_subset ht,Finset.disjoint_sdiff,e⟩

theorem split_step {k : ℕ} (l : P.card ≤ Q.card) (h : Q.card ≤ (k+2) * P.card) :
    ∃ T R, T ∪ R = Q ∧ Disjoint T R ∧ R.card ≤ T.card ∧
      P.card ≤ T.card ∧ T.card ≤ (k+1)*P.card := by
  let m := max P.card (Q.card-P.card)
  obtain ⟨T,ht,e⟩ := Finset.exists_subset_card_eq (show m ≤ Q.card from
    max_le l (Nat.sub_le _ _))
  refine ⟨T,Q \ T,Finset.union_sdiff_of_subset ht,Finset.disjoint_sdiff,?_⟩
  rw [Finset.card_sdiff_of_subset ht,e]
  unfold m
  rw [Nat.succ_mul] at h
  have a : P.card ≤ (k+1)*P.card := Nat.le_mul_of_pos_left P.card (Nat.succ_pos _)
  omega

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) [Module ℚ (Space (gaussian I u hu))]
  {A B : Region}

theorem absorb (d : ∀ n, Disjoint (A n) (B n)) (h : ∀ n, (B n).card ≤ (A n).card) :
    Linked I u hu A (fun n => A n ∪ B n) := by
  choose T R e dis sz using fun n => split_le (h n)
  have a (n) : T n ⊆ A n := (e n) ▸ Finset.subset_union_left
  have b (n) : R n ⊆ A n := (e n) ▸ Finset.subset_union_right
  have c := (repeatable I u hu T).enlarge (equal I u hu sz)
    (distinct I u hu (fun n => (d n).mono_left (a n)))
    (Linked.self I u hu R) (distinct I u hu dis)
    (distinct I u hu (fun n => (d n).symm.mono_right (b n)))
  rw [← plus I u hu dis,show (fun n => T n ∪ R n) = A from funext e,← plus I u hu d] at c
  exact c

theorem bounded_ratio (k : ℕ) (l : ∀ n, (A n).card ≤ (B n).card)
    (h : ∀ n, (B n).card ≤ (k+1)*(A n).card) : Linked I u hu A B := by
  induction k generalizing B with
  | zero =>
    apply equal
    intro n
    exact le_antisymm (l n) (by simpa using h n)
  | succ k ih =>
    choose T R e dis sz lo hi using fun n => split_step (k := k) (l n) (h n)
    have a := absorb I u hu dis sz
    rw [show (fun n => T n ∪ R n) = B from funext e] at a
    exact (ih lo hi).concat a

#print axioms split_le
#print axioms split_step
#print axioms absorb
#print axioms bounded_ratio

end Graviterra.ProbabilityMask
end
