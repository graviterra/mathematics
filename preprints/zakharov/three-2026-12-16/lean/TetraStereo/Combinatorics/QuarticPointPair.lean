import TetraStereo.Combinatorics.LatticeFlat

/-! # Pairing directions for point interpolation

A collection of at most 2k points, with at most k on any one ray
through the target (directions taken projectively), can be covered in
k steps. Remove one point from each of the two largest direction
classes. A third class of maximal permitted size is impossible.
-/
namespace Zakharov.Lattice
open Finset
open scoped Classical

theorem quartic_pair {ι : Type} (R : ι → ι → Prop) (S : Finset ι) (k : ℕ)
    (refl : ∀ x, R x x)
    (common : ∀ a b c, c ∈ S → R a c → R b c → R a b)
    (pos : S.Nonempty) (bound : S.card ≤ 2 * (k+1))
    (width : ∀ x ∈ S, (S.filter (R x)).card ≤ k+1) :
    ∃ x ∈ S, ∃ y ∈ S, (x = y ∨ ¬R y x) ∧
      ((S.erase x).erase y).card ≤ 2*k ∧
      ∀ z ∈ (S.erase x).erase y, (((S.erase x).erase y).filter (R z)).card ≤ k := by
  let C (t : ι) := S.filter (R t)
  obtain ⟨x,hx,mx⟩ := S.exists_max_image (fun t => (C t).card) pos
  by_cases small : S.card ≤ k + 1
  · have sz : ((S.erase x).erase x).card ≤ k := by
      rw [erase_idem,card_erase_of_mem hx]
      omega
    exact ⟨x,hx,x,hx,Or.inl rfl,by omega,
      fun z _ => (card_le_card (filter_subset _ _)).trans sz⟩
  have other : (S.filter fun y => ¬R y x).Nonempty := by
    by_contra empty
    have sub : S ⊆ C x := by
      intro y hy
      apply mem_filter.mpr
      refine ⟨hy,common x y x hx (refl x) ?_⟩
      exact of_not_not fun e => empty ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
    exact small ((card_le_card sub).trans (width x hx))
  obtain ⟨y,hy,my⟩ := exists_max_image _ (fun t => (C t).card) other
  obtain ⟨ys,yx⟩ := mem_filter.mp hy
  have ne : y ≠ x := by intro h; exact yx (h ▸ refl y)
  refine ⟨x,hx,y,ys,Or.inr yx,?_,?_⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne,ys⟩),card_erase_of_mem hx]
    omega
  intro z hz
  let U := (S.erase x).erase y
  have sub : U ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have zs := sub hz
  have cs : U.filter (R z) ⊆ C z := by
    intro t ht
    exact mem_filter.mpr ⟨sub (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  by_contra! big
  have full : k < (C z).card := big.trans_le (card_le_card cs)
  have absent (u : ι) (us : u ∈ S) (hu : u ∉ U) : ¬R z u := by
    intro rel
    have lt : (U.filter (R z)).card < (C z).card :=
      card_lt_card ⟨cs,fun bad => hu (mem_filter.mp (bad (mem_filter.mpr ⟨us,rel⟩))).1⟩
    have cap : (C z).card ≤ k+1 := width z zs
    exact (Nat.not_lt_of_ge cap) (Nat.lt_of_le_of_lt big lt)
  have zx := absent x hx (by simp [U])
  have zy := absent y ys (by simp [U])
  have tx := mx z zs
  have ty := my z (mem_filter.mpr ⟨zs,zx⟩)
  have sep (a b : ι) (h : ¬R a b) : Disjoint (C a) (C b) := by
    apply disjoint_left.mpr
    intro t ta tb
    exact h (common a b t (mem_filter.mp ta).1 (mem_filter.mp ta).2 (mem_filter.mp tb).2)
  have lim : (C z ∪ (C y ∪ C x)).card ≤ S.card :=
    card_le_card (union_subset (filter_subset _ _)
      (union_subset (filter_subset _ _) (filter_subset _ _)))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨sep z y zy,sep z x zx⟩),
      card_union_of_disjoint (sep y x yx)] at lim
  omega

assert_kernel_only quartic_pair
end Zakharov.Lattice
