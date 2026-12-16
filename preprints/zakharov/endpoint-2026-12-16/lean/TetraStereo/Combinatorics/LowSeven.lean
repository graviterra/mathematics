import TetraStereo.Combinatorics.LowSevenAdjacent

/-! # Six-label bound for small supports with private partners

Fix a block of four and three outside labels. Every private pair
inside the block has to meet the unique second block on the outside
triple. The blocks meet in just one label, so two private pairs
share that label. The preceding argument rules this out.
-/
namespace Zakharov.Lattice
open Finset
open scoped Classical

theorem low_seven {ι : Type} [DecidableEq ι] {A : Finset (Finset ι)} {S : Finset ι}
    (cover : ∀ R ⊆ S, R.card = 5 → ∃ F ∈ A, 4 ≤ (F ∩ R).card)
    (cap : ∀ F ∈ A, (F ∩ S).card ≤ 4)
    (uniq : ∀ F ∈ A, ∀ G ∈ A, F ≠ G → (F ∩ G ∩ S).card ≤ 2)
    (part : ∀ F ∈ A, (F ∩ S).card = 4 → ∀ i ∈ F ∩ S,
      ∃ j ∈ F ∩ S, j ≠ i ∧ ∀ G ∈ A, i ∈ G → j ∈ G → G = F) :
    S.card ≤ 6 := by
  by_contra! many
  have h : LowSeven.Rules A S := ⟨cover,cap,uniq,part⟩
  obtain ⟨R,subR,r5⟩ := exists_subset_card_eq (show 5 ≤ S.card by omega)
  obtain ⟨F,hF,ge⟩ := cover R subR r5
  have four : (F ∩ S).card = 4 := le_antisymm (cap F hF)
    (ge.trans (card_le_card (inter_subset_inter (Finset.Subset.refl F) subR)))
  obtain ⟨X,out,three⟩ := exists_subset_card_eq
    (show 3 ≤ (S \ F).card by rw [card_sdiff,four]; omega)
  have sub : X ⊆ S := out.trans sdiff_subset
  have off : ∀ k ∈ X, k ∉ F := fun k m => (mem_sdiff.mp (out m)).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (F ∩ S).card by omega)
  obtain ⟨j,hj,ne,pair⟩ := part F hF four i hi
  obtain ⟨G,hG,xg,_⟩ := h.force sub off three hi hj ne pair
  have one : (G ∩ (F ∩ S)).card ≤ 1 := by
    have dis : Disjoint X (G ∩ (F ∩ S)) := disjoint_left.mpr fun k m kg =>
      off k m (mem_inter.mp (mem_inter.mp kg).2).1
    have inc : G ∩ (F ∩ S) ⊆ G ∩ S :=
      inter_subset_inter (Finset.Subset.refl G) inter_subset_right
    have le := (card_le_card (union_subset (subset_inter xg sub) inc)).trans (cap G hG)
    rw [card_union_of_disjoint dis,three] at le
    omega
  have star (k : ι) (hk : k ∈ (F ∩ S) \ G) :
      ∃ c ∈ G ∩ (F ∩ S), c ≠ k ∧ ∀ H ∈ A, k ∈ H → c ∈ H → H = F := by
    obtain ⟨m,nm⟩ := mem_sdiff.mp hk
    obtain ⟨c,hc,ck,edge⟩ := part F hF four k m
    obtain ⟨H,hH,xh,hit⟩ := h.force sub off three m hc ck edge
    have eq := h.through hH hG sub xh xg three.ge
    subst H
    exact ⟨c,mem_inter.mpr ⟨hit.resolve_left nm,hc⟩,ck,edge⟩
  obtain ⟨D,rest,two⟩ := exists_subset_card_eq
    (show 2 ≤ ((F ∩ S) \ G).card by rw [card_sdiff,four]; omega)
  obtain ⟨d,e,de,rfl⟩ := card_eq_two.mp two
  have hd : d ∈ (F ∩ S) \ G := rest (by simp)
  have he : e ∈ (F ∩ S) \ G := rest (by simp)
  obtain ⟨c,hc,cd,left⟩ := star d hd
  obtain ⟨a,ha,ae,right⟩ := star e he
  have eq := card_le_one.mp one a ha c hc
  subst a
  exact h.adjacent sub off three (mem_inter.mp hc).2 (mem_sdiff.mp hd).1
    (mem_sdiff.mp he).1 cd.symm ae.symm de left right

assert_kernel_only low_seven
#print axioms Zakharov.Lattice.low_seven
end Zakharov.Lattice
