import TetraStereo.Combinatorics.LowSevenBlocks

/-! # Two private pairs in one block cannot meet if three labels lie outside

Adding the common endpoint to two leaves and any two outside labels
forces a block omitting that endpoint. Varying the two outside labels
would give incompatible choices of a four-block in the same five-set.
-/
namespace Zakharov.Lattice.LowSeven
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {A : Finset (Finset ι)} {S F X : Finset ι}

theorem Rules.adjacent (h : Rules A S)
    (sub : X ⊆ S) (off : ∀ k ∈ X, k ∉ F) (size : X.card = 3)
    {c d e : ι} (hc : c ∈ F ∩ S) (hd : d ∈ F ∩ S) (he : e ∈ F ∩ S)
    (dc : d ≠ c) (ec : e ≠ c) (de : d ≠ e)
    (left : ∀ G ∈ A, d ∈ G → c ∈ G → G = F)
    (right : ∀ G ∈ A, e ∈ G → c ∈ G → G = F) : False := by
  have nc : c ∉ X := fun m => off c m (mem_inter.mp hc).1
  have nd : d ∉ X := fun m => off d m (mem_inter.mp hd).1
  have ne : e ∉ X := fun m => off e m (mem_inter.mp he).1
  let R := insert d (insert e X)
  have subR : R ⊆ S := insert_subset (mem_inter.mp hd).2
    (insert_subset (mem_inter.mp he).2 sub)
  have count : R.card = 5 := by simp [R,de,nd,ne,size]
  obtain ⟨G,hG,k,hk,kg,inc⟩ := h.omit_one subR count
  have cardG : 4 ≤ (G ∩ R).card := by
    refine le_trans ?_ (card_le_card (subset_inter inc (erase_subset k R)))
    rw [card_erase_of_mem hk,count]
  have big : (X.erase k).card ≥ 2 := by
    by_cases m : k ∈ X
    · rw [card_erase_of_mem m,size]
    rw [erase_eq_of_notMem m,size]; decide
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (X.erase k).card by omega)
  have jx := mem_of_mem_erase hj
  have jg : j ∈ G := inc (mem_erase.mpr ⟨(mem_erase.mp hj).1,by simp [R,jx]⟩)
  have jr : j ∈ R := by simp [R,jx]
  let U := insert c (R.erase j)
  have subU : U ⊆ S := insert_subset (mem_inter.mp hc).2 ((erase_subset _ _).trans subR)
  have countU : U.card = 5 := by
    have no : c ∉ R.erase j := by simp [R,nc,dc.symm,ec.symm]
    unfold U
    rw [card_insert_of_notMem no,card_erase_of_mem jr,count]
  obtain ⟨H,hH,l,hl,lh,inside⟩ := h.omit_one subU countU
  have dh : d ∈ U := by
    have jd : j ≠ d := fun v => nd (v ▸ jx)
    simp [U,R,jd.symm]
  have eh : e ∈ U := by
    have je : j ≠ e := fun v => ne (v ▸ jx)
    simp [U,R,je.symm]
  have eq : l = c := by
    by_contra bad
    have ch : c ∈ H := inside (mem_erase.mpr ⟨Ne.symm bad,by simp [U]⟩)
    have hf : H = F := by
      by_cases dl : d = l
      · exact right H hH (inside (mem_erase.mpr ⟨dl ▸ de.symm,eh⟩)) ch
      exact left H hH (inside (mem_erase.mpr ⟨dl,dh⟩)) ch
    have two : 0 < ((X.erase j).erase l).card := by
      have m : (X.erase j).card = 2 := by rw [card_erase_of_mem jx,size]
      by_cases y : l ∈ X.erase j
      · rw [card_erase_of_mem y,m]; decide
      rw [erase_eq_of_notMem y,m]; decide
    obtain ⟨t,ht⟩ := card_pos.mp two
    obtain ⟨tl,tx⟩ := mem_erase.mp ht
    obtain ⟨tj,xt⟩ := mem_erase.mp tx
    apply off t xt
    rw [← hf]
    exact inside (mem_erase.mpr ⟨tl,by simp [U,R,tj,xt]⟩)
  have inc' : R.erase j ⊆ H := by
    intro a ha
    refine inside (mem_erase.mpr ⟨?_,mem_insert_of_mem ha⟩)
    rw [eq]
    intro ac
    have cr : c ∈ R := ac ▸ mem_of_mem_erase ha
    simp [R,nc,dc.symm,ec.symm] at cr
  have cardH : 4 ≤ (H ∩ R).card := by
    refine le_trans ?_ (card_le_card (subset_inter inc' (erase_subset j R)))
    rw [card_erase_of_mem jr,count]
  have same := h.four_unique hG hH subR count cardG cardH
  have all : R ⊆ G ∩ S := by
    intro t ht
    refine mem_inter.mpr ⟨?_,subR ht⟩
    by_cases tj : t = j
    · exact tj.symm ▸ jg
    rw [same]
    exact inc' (mem_erase.mpr ⟨tj,ht⟩)
  have := (card_le_card all).trans (h.cap G hG)
  omega

assert_kernel_only Rules.adjacent
end Zakharov.Lattice.LowSeven
