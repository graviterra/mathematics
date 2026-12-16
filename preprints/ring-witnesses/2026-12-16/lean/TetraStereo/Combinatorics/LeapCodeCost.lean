import TetraStereo.Combinatorics.UniversalNerveMultiSecond

/-!
# Private witnesses and the price of compressing several rows

A request in a minimal failure has a private candidate. The candidates covered
by any subfamily and the private candidates of all remaining rows are disjoint.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {n q : ℕ} [NeZero n] (hn : 3 ≤ n) (hq : q ≤ n.primeFactors.card)
    {S : Finset ℕ} (h : MinimalFailure n q S)
include hn hq h

theorem private_row {k : ℕ} (hk : k ∈ S) :
    ∃ P ∈ n.primeFactors.powersetCard q, P ⊆ missed n k ∧
      ∀ j ∈ S, P ⊆ missed n j → j = k := by
  obtain ⟨P,hp,no⟩ := (multi_candidates hn hq _).mp (h.2 _ (erase_ssubset hk))
  have unique (j : ℕ) (hj : j ∈ S) (sub : P ⊆ missed n j) : j = k :=
    Classical.byContradiction fun ne => no j (mem_coe.mpr (mem_erase.mpr ⟨ne,hj⟩)) sub
  obtain ⟨j,hj,sub⟩ := (multi_failure hn hq _).mp h.1 P hp
  exact ⟨P,hp,unique _ hj sub ▸ sub,unique⟩

theorem missed_inj : Set.InjOn (missed n) S := by
  intro k hk j hj e
  obtain ⟨P,_,sub,unique⟩ := private_row hn hq h hk
  exact (unique j hj (e ▸ sub)).symm

theorem group_cost {T : Finset ℕ} (ts : T ⊆ S) :
    S.card + (T.biUnion fun k => (missed n k).powersetCard q).card ≤
      n.primeFactors.card.choose q + T.card := by
  let U := T.biUnion fun k => (missed n k).powersetCard q
  have u : U ⊆ n.primeFactors.powersetCard q := by
    intro P hp
    obtain ⟨k,_,sub⟩ := mem_biUnion.mp hp
    exact powersetCard_mono (filter_subset _ _) sub
  let R := S \ T
  choose f hf sub uniq using fun k : ↥R => private_row hn hq h (mem_sdiff.mp k.property).1
  have into : univ.image f ⊆ n.primeFactors.powersetCard q \ U := by
    intro P hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    refine mem_sdiff.mpr ⟨hf k,fun yes => ?_⟩
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp yes
    exact (mem_sdiff.mp k.property).2 (uniq k j (ts hj) (mem_powersetCard.mp e).1 ▸ hj)
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (uniq j _ (mem_sdiff.mp i.property).1 (e ▸ sub i))
  have bound := card_le_card into
  rw [card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] at bound
  have a := card_sdiff_add_card_eq_card u
  rw [card_powersetCard] at a
  have b := card_sdiff_add_card_eq_card ts
  change R.card + T.card = S.card at b
  change S.card + U.card ≤ _
  omega

theorem two_cost {k j : ℕ} (hk : k ∈ S) (hj : j ∈ S) :
    S.card + ((missed n k).powersetCard q ∪ (missed n j).powersetCard q).card ≤
      n.primeFactors.card.choose q + 2 := by
  have c := group_cost hn hq h (show ({k,j} : Finset ℕ) ⊆ S by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption)
  rw [biUnion_insert, singleton_biUnion] at c
  have b := card_pair_eq_one_or_two (a := k) (b := j)
  omega

omit hn hq h in
theorem choose_big (pos : 1 < q) {b : ℕ} (big : q+2 ≤ b) :
    2*q+1 < b.choose q := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose q big)
  rw [show (q+2).choose q = (q+2).choose 2 by
    simpa using (Nat.choose_symm (show q ≤ q+2 by omega)).symm, Nat.choose_two_right]
  have a : q * 2 ≤ q * q := Nat.mul_le_mul_left _ pos
  rw [show q+2-1 = q+1 by omega, Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_add]
  omega

theorem size_cap (pos : 1 < q) (near : n.primeFactors.card.choose q ≤ S.card + 2*q)
    {k : ℕ} (hk : k ∈ S) : (missed n k).card ≤ q+1 := by
  by_contra! b
  have := multi_deficit hn hq h hk
  have := choose_big pos b
  omega

theorem size_floor {k : ℕ} (hk : k ∈ S) : q ≤ (missed n k).card := by
  obtain ⟨P,hp,sub,_⟩ := private_row hn hq h hk
  exact (mem_powersetCard.mp hp).2 ▸ card_le_card sub

assert_kernel_only private_row
assert_kernel_only missed_inj
assert_kernel_only group_cost
assert_kernel_only two_cost
assert_kernel_only choose_big
assert_kernel_only size_cap
assert_kernel_only size_floor

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
