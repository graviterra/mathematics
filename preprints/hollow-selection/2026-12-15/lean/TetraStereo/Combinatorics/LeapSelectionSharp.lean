import TetraStereo.Combinatorics.LeapSelectionAssembly

/-! # The exact testing depth for p-term obstructions -/

namespace EmptySimplex.Leap.Selection
open EmptySimplex.Contraction EmptySimplexPacking Finset
open scoped Classical

/-- With p-label tests every choice of representatives is hollow. The proof
requires neither a dimension bound nor any counting hypotheses. -/
theorem every_selection {p r : ℕ} {X : Type} (S : X → Set (Space p r))
    (hd : ∀ x z, ∀ y ∈ S x, y ∈ S z → x = z)
    (h : ∀ T : Finset X, T.card ≤ p →
      Hollow p (fun y : ↥(⋃ x ∈ T, S x) ↦ y.val))
    (v : X → Space p r) (hv : ∀ x, v x ∈ S x) : Hollow p v := by
  intro f hz i j
  let T := univ.image f
  have ht : T.card ≤ p := card_image_le.trans (by simp)
  have hin (l : Fin p) : v (f l) ∈ ⋃ x ∈ T, S x :=
    Set.mem_iUnion.mpr ⟨f l,Set.mem_iUnion.mpr ⟨mem_image_of_mem _ (mem_univ l),hv _⟩⟩
  have e : v (f i) = v (f j) := congrArg Subtype.val
    (h T ht (fun l ↦ ⟨v (f l),hin l⟩) hz i j)
  exact hd _ _ _ (hv _) (e.symm ▸ hv (f j))

/-- All of the negative conclusions, including failure of every transversal,
hold simultaneously on a single family at p−1. -/
theorem sharp (p s C : ℕ) [Fact p.Prime] (hp : 2 < p) (hs : 0 < s) (hC : 0 < C) :
    ∃ (r : ℕ) (X : Type) (_ : Fintype X) (S : X → Set (Space p r)),
    (∀ x, (S x).Nonempty) ∧
    (∀ x z, ∀ y ∈ S x, y ∈ S z → x = z) ∧
    ProperHollow S ∧
    (∀ x : Fin p → X, count S x % (p^s) = if Same x then 1 else 0) ∧
    Misses S C ∧
    (¬ ∃ v : X → Space p r, (∀ x, v x ∈ S x) ∧ Hollow p v) ∧
    ∃ T : Finset X, T.card = p ∧ ¬ Hollow p (fun y : ↥(⋃ x ∈ T, S x) ↦ y.val) := by
  obtain ⟨r,X,fx,S,hn,hd,hh,hc,hm⟩ := obstruction p s C hp hs hC
  have no := no_selection hC hm
  refine ⟨r,X,fx,S,hn,hd,hh,hc,hm,no,?_⟩
  by_contra! all
  choose v hv using hn
  refine no ⟨v,hv,every_selection S hd ?_ v hv⟩
  intro T ht
  exact ht.eq_or_lt.elim (all T) (hh T)

assert_kernel_only every_selection
assert_kernel_only sharp

end EmptySimplex.Leap.Selection
