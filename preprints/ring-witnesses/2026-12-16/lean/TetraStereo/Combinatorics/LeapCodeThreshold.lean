import TetraStereo.Combinatorics.LeapCodeCost
import TetraStereo.Combinatorics.LeapCodeDistance

/-!
# The first deficit at which an entire balanced cut can disappear

For two primes on each side the two enlarged rows have one common candidate.
With three or more primes per side their shadows are disjoint.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

def threshold (q : ℕ) := 2*q - Nat.choose 2 q

theorem threshold_two : threshold 2 = 3 := by decide

theorem threshold_large {q : ℕ} (pos : 2 < q) : threshold q = 2*q := by
  rw [threshold,Nat.choose_eq_zero_of_lt pos,Nat.sub_zero]

variable {n q k j : ℕ} {W B C : Finset ℕ}

theorem shadow_cost (b : B.card = q+1) (c : C.card = q+1) :
    (B.powersetCard q ∪ C.powersetCard q).card + (B ∩ C).card.choose q = 2*q+2 := by
  have eq : B.powersetCard q ∩ C.powersetCard q = (B ∩ C).powersetCard q := by
    ext P
    simp only [mem_inter,mem_powersetCard,subset_inter_iff]
    tauto
  have a := card_union_add_card_inter (B.powersetCard q) (C.powersetCard q)
  rw [eq,card_powersetCard,card_powersetCard,card_powersetCard,b,c,choose_succ_self_right] at a
  omega

theorem meet_two (w : W.card = 2*q) (b : B.card = q+1) (c : C.card = q+1)
    (u : B ∪ C = W) : (B ∩ C).card = 2 := by
  have a := card_union_add_card_inter B C
  rw [u,w,b,c] at a
  omega

theorem covering_cost (pos : 1 < q) (w : W.card = 2*q) (b : B.card = q+1)
    (c : C.card = q+1) (u : B ∪ C = W) :
    (B.powersetCard q ∪ C.powersetCard q).card = threshold q + 2 := by
  have x := shadow_cost b c
  rw [meet_two w b c u] at x
  by_cases sm : q = 2
  · subst q
    rw [threshold_two]
    have : Nat.choose 2 2 = 1 := by decide
    omega
  have big : 2 < q := by omega
  rw [Nat.choose_eq_zero_of_lt big] at x
  rw [threshold_large big]
  omega

variable [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (pos : 1 < q) {S : Finset ℕ} (h : MinimalFailure n q S)
include hn w pos h

theorem loss_structure (near : n.primeFactors.card.choose q ≤ S.card + threshold q)
    (loss : ¬ Complete n.primeFactors q (S.image (missed n))) :
    S.card + threshold q = n.primeFactors.card.choose q ∧
    ∃ k ∈ S, ∃ j ∈ S, (missed n k).card = q+1 ∧ (missed n j).card = q+1 ∧
      missed n k ∪ missed n j = n.primeFactors := by
  unfold Complete at loss
  push Not at loss
  obtain ⟨A,ha,na,nb⟩ := loss
  have hq : q ≤ n.primeFactors.card := by omega
  have cap : n.primeFactors.card.choose q ≤ S.card + 2*q :=
    near.trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
  have pick (P : Finset ℕ) (hp : P ∈ n.primeFactors.powersetCard q)
      (no : P ∉ S.image (missed n)) :
      ∃ k ∈ S, P ⊆ missed n k ∧ (missed n k).card = q+1 := by
    obtain ⟨k,hk,sub⟩ := (multi_failure hn hq _).mp h.1 P hp
    have small := size_cap hn hq h pos cap hk
    refine ⟨k,hk,sub,?_⟩
    by_contra ne
    have sz := (mem_powersetCard.mp hp).2
    exact no (mem_image.mpr ⟨k,hk,(eq_of_subset_of_card_le sub (by omega)).symm⟩)
  obtain ⟨k,hk,b,kc⟩ := pick A ha na
  obtain ⟨j,hj,c,jc⟩ := pick _ (complement_layer w ha) nb
  have u : missed n k ∪ missed n j = n.primeFactors := by
    refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro p hp
    by_cases e : p ∈ A
    · exact mem_union_left _ (b e)
    exact mem_union_right _ (c (mem_sdiff.mpr ⟨hp,e⟩))
  have t := two_cost hn hq h hk hj
  rw [covering_cost pos w kc jc u] at t
  exact ⟨by omega,k,hk,j,hj,kc,jc,u⟩

theorem before_loss (near : n.primeFactors.card.choose q < S.card + threshold q) :
    Complete n.primeFactors q (S.image (missed n)) := by
  by_contra loss
  exact near.ne (loss_structure hn w pos h near.le loss).1.symm

theorem before_loss_code (near : n.primeFactors.card.choose q < S.card + threshold q)
    {a : ℕ} (ha : a ∈ n.primeFactors) :
    let D := cuts n.primeFactors q (S.image (missed n)) a
    D.card = (2*q-1).choose (q-1) ∧
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r → dist D p r = (2*q-2).choose (q-1) := by
  dsimp only
  rw [all_cuts (before_loss hn w pos h near),full_length (by omega : 0 < q) ha,w]
  exact ⟨rfl,fun _ hp _ hr ne => full_distance w ha hp hr ne⟩

theorem runner_up (size : S.card + q = n.primeFactors.card.choose q) :
    ∃ k ∈ S, (missed n k).card = q+1 ∧
      S.image (missed n) = insert (missed n k)
        (n.primeFactors.powersetCard q \ (missed n k).powersetCard q) := by
  have hq : q ≤ n.primeFactors.card := by omega
  have cap : n.primeFactors.card.choose q ≤ S.card + 2*q := by omega
  have big : ∃ k ∈ S, (missed n k).card = q+1 := by
    by_contra! no
    have sub : n.primeFactors.powersetCard q ⊆ S.image (missed n) := by
      intro P hp
      obtain ⟨k,hk,b⟩ := (multi_failure hn hq _).mp h.1 P hp
      have := no k hk
      have := size_cap hn hq h pos cap hk
      have := (mem_powersetCard.mp hp).2
      exact mem_image.mpr ⟨k,hk,(eq_of_subset_of_card_le b (by omega)).symm⟩
    have l := (card_le_card sub).trans card_image_le
    rw [card_powersetCard] at l
    omega
  obtain ⟨k,hk,b⟩ := big
  have other (j : ℕ) (hj : j ∈ S) (ne : j ≠ k) : (missed n j).card = q := by
    have := size_cap hn hq h pos cap hj
    have := size_floor hn hq h hj
    by_contra no
    have c : (missed n j).card = q+1 := by omega
    have small : (missed n k ∩ missed n j).card ≤ q := by
      by_contra! l
      have ek := eq_of_subset_of_card_le (inter_subset_left (s₁ := missed n k)
        (s₂ := missed n j)) (by omega)
      have ej := eq_of_subset_of_card_le (inter_subset_right (s₁ := missed n k)
        (s₂ := missed n j)) (by omega)
      exact ne (missed_inj hn hq h hj hk (ej.symm.trans ek))
    have a := Nat.choose_le_choose q small
    rw [Nat.choose_self] at a
    have := two_cost hn hq h hk hj
    have := shadow_cost b c
    omega
  refine ⟨k,hk,b,Subset.antisymm ?_ ?_⟩
  · intro P hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    by_cases e : j = k
    · subst j
      exact mem_insert_self _ _
    refine mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨filter_subset _ _,other j hj e⟩,fun bad => ?_⟩)
    obtain ⟨P,_,s,u⟩ := private_row hn hq h hj
    exact e (u _ hk (s.trans (mem_powersetCard.mp bad).1)).symm
  intro P hp
  rcases mem_insert.mp hp with rfl|m
  · exact mem_image_of_mem _ hk
  obtain ⟨l,no⟩ := mem_sdiff.mp m
  obtain ⟨j,hj,s⟩ := (multi_failure hn hq _).mp h.1 P l
  have ne : j ≠ k := fun e => no (mem_powersetCard.mpr ⟨e ▸ s,(mem_powersetCard.mp l).2⟩)
  exact mem_image.mpr ⟨j,hj,(eq_of_subset_of_card_le s
    (by rw [other j hj ne,(mem_powersetCard.mp l).2])).symm⟩

assert_kernel_only threshold_two
assert_kernel_only threshold_large
assert_kernel_only shadow_cost
assert_kernel_only meet_two
assert_kernel_only covering_cost
assert_kernel_only loss_structure
assert_kernel_only before_loss
assert_kernel_only before_loss_code
assert_kernel_only runner_up

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
