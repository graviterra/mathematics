import TetraStereo.Combinatorics.ScopeCharts
import TetraStereo.Combinatorics.LossGridBlocks

/-! # Transfer exact independence across a common chart

The product and both factors are evaluated through one comparison on
the disjoint sum of the two indexing families. The comparison must
preserve joint tests, even when each marginal rank is already known.
-/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric
noncomputable section
variable {Λ Γ ι κ J K : Type} {m n p : ℕ} {S : SignedSelection.Rules}
  {h : SignedSelection.Output S}
local notation "Y" => Family.series (universeOf h)

private theorem reindex_pulls (a : Term Λ m) (l : List (Fin m → Fin p → ℚ)) (q : Λ → Γ) :
    (BlockProgram.pulls a l).reindex q = BlockProgram.pulls (a.reindex q) l := by
  induction l with
  | nil => rfl
  | cons t l ih => exact congrArg (Term.meet (.pull t (a.reindex q))) ih

theorem reindex_matrix (a : Term Λ m) (b : Term Λ n) (q : Λ → Γ) :
    (BlockProgram.matrix a b).reindex q = BlockProgram.matrix (a.reindex q) (b.reindex q) := by
  simp only [BlockProgram.matrix,Term.reindex,reindex_pulls]

private theorem placed (F : Finset ℕ → Set (Sample h)) (I : Finset ℕ)
    (f : J → Sample h) (u : ∀ i, f i ∈ F I) (a : Term (J × ℝ) m) :
    BlockProgram.onBlock (Series.ownReal (belongs F)) I (a.reindex (Prod.map f id)) := by
  induction a with
  | zero | all => trivial
  | gen i =>
    letI := GridMetric.metric (realized (Y).target)
    change (Y).reading (f i.1) ∈ generatedBy (F I)
    exact subset_closure (Set.mem_image_of_mem (Y).reading (u i.1))
  | join _ _ l r | meet _ _ l r => exact ⟨l,r⟩
  | push _ _ e | pull _ _ e => exact e

namespace Charts
variable [DecidableEq ι] (D : Charts h ι κ)

theorem factor_of_tagged (x : J → κ) (y : K → κ) {s : Finset ι}
    (sx : ∀ i, D.dom (x i) ⊆ s) (sy : ∀ i, D.dom (y i) ⊆ s)
    (f : J → Sample h) (g : K → Sample h)
    (e : Sample.SameRanks (Sum.elim (D.eval s ∘ x) (D.eval s ∘ y)) (Sum.elim f g))
    {tag : ℕ → ℕ → ℕ} {I L : Finset ℕ} (d : Disjoint I L)
    (u : ∀ i, f i ∈ LossGrid.tagged h tag I) (v : ∀ i, g i ∈ LossGrid.tagged h tag L)
    (a : Term (J × ℝ) m) (b : Term (K × ℝ) n) :
    D.globalTable.r (BlockProgram.matrix (a.reindex (Prod.map x id)) (b.reindex (Prod.map y id))) =
      D.globalTable.r (a.reindex (Prod.map x id)) * D.globalTable.r (b.reindex (Prod.map y id)) := by
  have support : ∀ i, D.dom (Sum.elim x y i) ⊆ s := by
    rintro (i|i)
    · exact sx i
    · exact sy i
  have eq : D.eval s ∘ Sum.elim x y = Sum.elim (D.eval s ∘ x) (D.eval s ∘ y) := by
    funext i
    cases i <;> rfl
  have transfer {r : ℕ} (t : Term ((J ⊕ K) × ℝ) r) :
      D.globalTable.r (t.reindex (Prod.map (Sum.elim x y) id)) =
        (Y).realRules.r (t.reindex (Prod.map (Sum.elim f g) id)) := by
    rw [D.compute_family (Sum.elim x y) support,eq]
    exact e.2 t
  let a' := a.reindex (Prod.map (Sum.inl : J → J ⊕ K) id)
  let b' := b.reindex (Prod.map (Sum.inr : K → J ⊕ K) id)
  have A := transfer a'
  have B := transfer b'
  have M := transfer (BlockProgram.matrix a' b')
  simp only [a',b',reindex_matrix,reindex_twice] at M A B
  refine M.trans (Eq.trans ?_ (congrArg₂ (· * ·) A B).symm)
  exact (LossGrid.independent h tag).2
    ⟨_,a.reindex (Prod.map f id)⟩ ⟨_,b.reindex (Prod.map g id)⟩
    ⟨_,BlockProgram.matrix (a.reindex (Prod.map f id)) (b.reindex (Prod.map g id))⟩
    ⟨⟨I,L,d,placed _ I f u a,placed _ L g v b⟩,rfl⟩

theorem factor (x : J → κ) (y : K → κ) {s : Finset ι}
    (sx : ∀ i, D.dom (x i) ⊆ s) (sy : ∀ i, D.dom (y i) ⊆ s)
    (f : J → Sample h) (g : K → Sample h)
    (e : Sample.SameRanks (Sum.elim (D.eval s ∘ x) (D.eval s ∘ y)) (Sum.elim f g))
    (u : ∀ i, f i ∈ LossGrid.tagged h (fun _ j => (Nat.unpair j).1) {0})
    (v : ∀ i, g i ∈ LossGrid.tagged h (fun _ j => (Nat.unpair j).1) {1})
    {m n : ℕ} (a : Term (J × ℝ) m) (b : Term (K × ℝ) n) :
    D.globalTable.r (BlockProgram.matrix (a.reindex (Prod.map x id)) (b.reindex (Prod.map y id))) =
      D.globalTable.r (a.reindex (Prod.map x id)) * D.globalTable.r (b.reindex (Prod.map y id)) :=
  D.factor_of_tagged x y sx sy f g e (by simp) u v a b

#print axioms reindex_matrix
#print axioms factor_of_tagged
#print axioms factor
end Charts
end
end Graviterra.Scope
