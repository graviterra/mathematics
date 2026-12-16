import TetraStereo.Combinatorics.UniversalNerveMultiSharp

/-!
# Rigidity at the maximum obstruction size and a gap directly below it

For each shift of a minimal failure, charge that shift for all q-tuples
it excludes, and charge every other shift for at least one additional
tuple. A shift missing more than q prime divisors costs at least q+1.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
open Nat

variable {n q : ℕ} [NeZero n] (hn : 3 ≤ n) (hq : q ≤ n.primeFactors.card) {S : Finset ℕ}
include hn hq

/-- A single request k excludes all the q-subsets of its missed set.
Choosing one request per remaining candidate suffices to witness failure. -/
theorem multi_deficit (h : MinimalFailure n q S) {k : ℕ} (hk : k ∈ S) :
    S.card + (missed n k).card.choose q ≤ n.primeFactors.card.choose q + 1 := by
  let rest := n.primeFactors.powersetCard q \ (missed n k).powersetCard q
  have reject (P : ↥rest) : ∃ j ∈ S, P.val ⊆ missed n j :=
    (multi_failure hn hq _).mp h.1 P.val (Finset.mem_sdiff.mp P.property).1
  choose f sub miss using reject
  let T := insert k (Finset.univ.image f)
  have ts : T ⊆ S := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|u
    · exact hk
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp u
    exact sub P
  have st : S ⊆ T := by
    by_contra b
    obtain ⟨P,hp,hit⟩ := (multi_candidates hn hq T).mp (h.2 T ⟨ts,b⟩)
    have r : P ∈ rest := Finset.mem_sdiff.mpr ⟨hp,fun e =>
      hit k (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) (Finset.mem_powersetCard.mp e).1⟩
    exact hit (f ⟨P,r⟩) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (Finset.mem_univ _)))) (miss ⟨P,r⟩)
  have small : S.card ≤ rest.card + 1 := by
    refine (Finset.card_le_card st).trans ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _
  have count : rest.card + (missed n k).card.choose q = n.primeFactors.card.choose q := by
    rw [← Finset.card_powersetCard,← Finset.card_powersetCard]
    exact Finset.card_sdiff_add_card_eq_card
      (Finset.powersetCard_mono (Finset.filter_subset _ _))
  omega

/-- Uniform missed sets are forced as soon as the deficit is less than q. -/
theorem multi_near (h : MinimalFailure n q S)
    (near : n.primeFactors.card.choose q < S.card + q) :
    S.image (missed n) = n.primeFactors.powersetCard q ∧ Set.InjOn (missed n) S := by
  have small (k : ℕ) (hk : k ∈ S) : (missed n k).card ≤ q := by
    by_contra! b
    have bound := multi_deficit hn hq h hk
    have large := Nat.choose_le_choose q (show q+1 ≤ (missed n k).card from b)
    rw [Nat.choose_succ_self_right] at large
    omega
  have sub : n.primeFactors.powersetCard q ⊆ S.image (missed n) := by
    intro P hp
    obtain ⟨k,hk,miss⟩ := (multi_failure hn hq _).mp h.1 P hp
    have le := small k hk
    rw [← (Finset.mem_powersetCard.mp hp).2] at le
    exact Finset.mem_image.mpr ⟨k,hk,(Finset.eq_of_subset_of_card_le miss le).symm⟩
  have le : S.card ≤ (n.primeFactors.powersetCard q).card := by
    rw [Finset.card_powersetCard]
    exact multi_bound hn hq h
  exact ⟨(Finset.eq_of_subset_of_card_le sub (Finset.card_image_le.trans le)).symm,
    Finset.card_image_iff.mp (le_antisymm Finset.card_image_le (le.trans (Finset.card_le_card sub)))⟩

/-- For positive budgets, the maximum is attained precisely when the missed
sets run through the whole q-th layer without repetition. -/
theorem multi_extremal (pos : 0 < q) :
    (MinimalFailure n q S ∧ S.card = n.primeFactors.card.choose q) ↔
      S.image (missed n) = n.primeFactors.powersetCard q ∧ Set.InjOn (missed n) S := by
  constructor
  · rintro ⟨h,size⟩
    exact multi_near hn hq h (by omega)
  rintro ⟨all,inj⟩
  refine ⟨⟨(multi_failure hn hq _).mpr ?_,?_⟩,?_⟩
  · intro P hp
    rw [← all] at hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨k,hk,Finset.Subset.refl _⟩
  · have layer (k : ℕ) (hk : k ∈ S) : missed n k ∈ n.primeFactors.powersetCard q :=
      all ▸ (Finset.mem_image_of_mem (missed n) hk)
    intro T sub
    obtain ⟨k,hk,nk⟩ := Finset.exists_of_ssubset sub
    refine (multi_candidates hn hq T).mpr ⟨_,layer k hk,?_⟩
    intro j hj miss
    have js := sub.1 (Finset.mem_coe.mp hj)
    have eq := Finset.eq_of_subset_of_card_le miss (by
      rw [(Finset.mem_powersetCard.mp (layer k hk)).2,(Finset.mem_powersetCard.mp (layer j js)).2])
    exact nk ((inj hk js eq).symm ▸ Finset.mem_coe.mp hj)
  rw [← Finset.card_image_iff.mpr inj,all,Finset.card_powersetCard]

/-- There is no minimal failure of size C−1 through C−(q−1). -/
theorem multi_gap (h : MinimalFailure n q S) (lt : S.card < n.primeFactors.card.choose q) :
    S.card + q ≤ n.primeFactors.card.choose q := by
  by_contra! near
  obtain ⟨all,inj⟩ := multi_near hn hq h near
  rw [← Finset.card_image_iff.mpr inj,all,Finset.card_powersetCard] at lt
  exact (lt_irrefl _ lt)

assert_kernel_only multi_deficit
assert_kernel_only multi_near
assert_kernel_only multi_extremal
assert_kernel_only multi_gap

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
