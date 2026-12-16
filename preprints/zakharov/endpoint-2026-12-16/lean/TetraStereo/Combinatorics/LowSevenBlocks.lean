import TetraStereo.Combinatorics.SlotPattern

/-! # Private pairs and a triple outside a four-element block

A block meeting any five labels in four is uniquely determined. Pairing
a private pair of the block with any three outside labels forces a new
block containing the outside triple and one endpoint of that pair.
-/
namespace Zakharov.Lattice.LowSeven
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {A : Finset (Finset ι)} {S R F G X : Finset ι}

structure Rules (A : Finset (Finset ι)) (S : Finset ι) : Prop where
  cover : ∀ R ⊆ S, R.card = 5 → ∃ F ∈ A, 4 ≤ (F ∩ R).card
  cap : ∀ F ∈ A, (F ∩ S).card ≤ 4
  uniq : ∀ F ∈ A, ∀ G ∈ A, F ≠ G → (F ∩ G ∩ S).card ≤ 2
  part : ∀ F ∈ A, (F ∩ S).card = 4 → ∀ i ∈ F ∩ S,
    ∃ j ∈ F ∩ S, j ≠ i ∧ ∀ G ∈ A, i ∈ G → j ∈ G → G = F

variable (h : Rules A S)
include h

theorem Rules.omit_one (sub : R ⊆ S) (size : R.card = 5) :
    ∃ G ∈ A, ∃ k ∈ R, k ∉ G ∧ R.erase k ⊆ G := by
  obtain ⟨G,hG,large⟩ := h.cover R sub size
  have small := (card_le_card (inter_subset_inter (Finset.Subset.refl G) sub)).trans (h.cap G hG)
  have one : (R \ G).card = 1 := by
    rw [card_sdiff]
    omega
  obtain ⟨k,eq⟩ := card_eq_one.mp one
  have hk : k ∈ R \ G := by rw [eq]; simp
  refine ⟨G,hG,k,(mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2,?_⟩
  intro i hi
  obtain ⟨ne,m⟩ := mem_erase.mp hi
  by_contra off
  exact ne (mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨m,off⟩))

theorem Rules.through (hF : F ∈ A) (hG : G ∈ A) (sub : X ⊆ S)
    (left : X ⊆ F) (right : X ⊆ G) (size : 3 ≤ X.card) : F = G := by
  by_contra ne
  have le := (card_le_card (subset_inter (subset_inter left right) sub)).trans
    (h.uniq F hF G hG ne)
  omega

theorem Rules.four_unique (hF : F ∈ A) (hG : G ∈ A) (sub : R ⊆ S) (size : R.card = 5)
    (left : 4 ≤ (F ∩ R).card) (right : 4 ≤ (G ∩ R).card) : F = G := by
  have le := card_le_card (union_subset
    (inter_subset_right (s₁:=F) (s₂:=R)) (inter_subset_right (s₁:=G) (s₂:=R)))
  have e := card_union_add_card_inter (F ∩ R) (G ∩ R)
  exact h.through hF hG ((inter_subset_left.trans inter_subset_right).trans sub)
    (inter_subset_left.trans inter_subset_left)
    (inter_subset_right.trans inter_subset_left) (X := F ∩ R ∩ (G ∩ R)) (by omega)

theorem Rules.force (sub : X ⊆ S) (off : ∀ k ∈ X, k ∉ F)
    (size : X.card = 3) {i j : ι} (hi : i ∈ F ∩ S) (hj : j ∈ F ∩ S) (ne : j ≠ i)
    (pair : ∀ G ∈ A, i ∈ G → j ∈ G → G = F) :
    ∃ G ∈ A, X ⊆ G ∧ (i ∈ G ∨ j ∈ G) := by
  have ni : i ∉ X := fun m => off i m (mem_inter.mp hi).1
  have nj : j ∉ X := fun m => off j m (mem_inter.mp hj).1
  let R := insert i (insert j X)
  have subR : R ⊆ S := insert_subset (mem_inter.mp hi).2
    (insert_subset (mem_inter.mp hj).2 sub)
  have count : R.card = 5 := by simp [R,ne.symm,ni,nj,size]
  obtain ⟨G,hG,k,hk,kg,inc⟩ := h.omit_one subR count
  have avoid : ¬ (i ∈ G ∧ j ∈ G) := by
    intro both
    have eq := pair G hG both.1 both.2
    have many : 0 < (X.erase k).card := by
      by_cases m : k ∈ X
      · rw [card_erase_of_mem m,size]; decide
      rw [erase_eq_of_notMem m,size]; decide
    obtain ⟨a,ha⟩ := card_pos.mp many
    apply off a (mem_of_mem_erase ha)
    rw [← eq]
    exact inc (mem_erase.mpr ⟨(mem_erase.mp ha).1,by simp [R,mem_of_mem_erase ha]⟩)
  have hit : k = i ∨ k = j := by
    by_contra! bad
    exact avoid ⟨inc (mem_erase.mpr ⟨bad.1.symm,by simp [R]⟩),
      inc (mem_erase.mpr ⟨bad.2.symm,by simp [R]⟩)⟩
  refine ⟨G,hG,?_,?_⟩
  · intro a ha
    refine inc (mem_erase.mpr ⟨?_,by simp [R,ha]⟩)
    rintro rfl
    exact hit.elim (fun e => ni (e ▸ ha)) (fun e => nj (e ▸ ha))
  rcases hit with rfl|rfl
  · exact .inr (inc (mem_erase.mpr ⟨ne,by simp [R]⟩))
  exact .inl (inc (mem_erase.mpr ⟨ne.symm,by simp [R]⟩))

assert_kernel_only Rules.force
assert_kernel_only Rules.four_unique
end Zakharov.Lattice.LowSeven
