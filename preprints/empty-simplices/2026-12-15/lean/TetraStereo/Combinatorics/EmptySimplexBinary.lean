import TetraStereo.Combinatorics.EmptySimplexPacking
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-!
# Binary constructions from a count of forbidden sets

At each step exclude the negatives of sums on previous odd sets of size
at most 2k−1. Such an odd set in n−1 slots is the symmetric difference
of a k-set and a (k−1)-set, by adding the same fillers to its two parts.
-/

namespace EmptySimplexBinary

open Finset EmptySimplexPacking

variable {n k r : ℕ} {ι : Type*} [DecidableEq ι]

/-- All odd subsets of sizes 1, 3, ..., 2k−1. -/
def bad (T : Finset ι) (k : ℕ) :=
  (Finset.range k).biUnion fun j => T.powersetCard (2*j+1)

theorem bad_sum (T : Finset ι) (k : ℕ) :
    (bad T k).card ≤ ∑ j ∈ Finset.range k, T.card.choose (2*j+1) := by
  unfold bad
  simpa only [card_powersetCard] using
    (card_biUnion_le (s := Finset.range k) (t := fun j => T.powersetCard (2*j+1)))

/-- Represent an odd subset as the symmetric difference of adjacent layers. -/
theorem bad_product (T : Finset ι) (h : 2*k ≤ T.card + 1) :
    (bad T k).card ≤ T.card.choose k * T.card.choose (k-1) := by
  let pairs := (T.powersetCard k) ×ˢ (T.powersetCard (k-1))
  let diff (s : Finset ι × Finset ι) := (s.1 \ s.2) ∪ (s.2 \ s.1)
  have cover : bad T k ⊆ pairs.image diff := by
    intro S hS
    obtain ⟨j, hj, he⟩ := mem_biUnion.mp hS
    rw [mem_range] at hj
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
    obtain ⟨A, ha, hca⟩ := exists_subset_card_eq (show j+1 ≤ S.card by omega)
    obtain ⟨F, hf, hcf⟩ := exists_subset_card_eq
      (show k-(j+1) ≤ (T \ S).card by rw [card_sdiff_of_subset hs]; omega)
    have d₁ : Disjoint A F := disjoint_left.mpr fun _ hm hn =>
      (mem_sdiff.mp (hf hn)).2 (ha hm)
    have d₂ : Disjoint (S \ A) F := disjoint_left.mpr fun _ hm hn =>
      (mem_sdiff.mp (hf hn)).2 (mem_sdiff.mp hm).1
    have hft : F ⊆ T := hf.trans sdiff_subset
    refine mem_image.mpr ⟨(A ∪ F, (S \ A) ∪ F), mem_product.mpr ⟨?_,?_⟩,?_⟩
    · apply mem_powersetCard.mpr
      exact ⟨union_subset (ha.trans hs) hft, by rw [card_union_of_disjoint d₁]; omega⟩
    · apply mem_powersetCard.mpr
      exact ⟨union_subset (sdiff_subset.trans hs) hft, by
        rw [card_union_of_disjoint d₂, card_sdiff_of_subset ha]; omega⟩
    · ext i
      simp only [diff, mem_union, mem_sdiff]
      by_cases him : i ∈ S
      · have hif : i ∉ F := fun hi => (mem_sdiff.mp (hf hi)).2 him
        by_cases hia : i ∈ A <;> simp [him, hif, hia]
      · have hia : i ∉ A := fun hi => him (ha hi)
        simp [him, hia]
  refine (card_le_card cover).trans (card_image_le.trans ?_)
  simp [pairs]

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
private theorem sum_update (v : Fin n → G) (i : Fin n) (z : G)
    {S : Finset (Fin n)} (hi : i ∉ S) :
    ∑ j ∈ S, Function.update v i z j = ∑ j ∈ S, v j := by
  apply sum_congr rfl
  intro j hj
  exact Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) z v

/-- Choose labels successively. Only the labels at used indices matter. -/
theorem avoid (h : ∀ i : Fin n, (bad (univ.erase i) k).card < Fintype.card G)
    (A : Finset (Fin n)) :
    ∃ v : Fin n → G, ∀ S ⊆ A, ∀ j ≤ k, S.card = j*2 →
      (∑ x ∈ S, v x) = 0 → S = ∅ := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ hs _ _ _ _ => subset_empty.mp hs⟩
  | @insert i A _ ih =>
    obtain ⟨v, hv⟩ := ih
    let banned := (bad (univ.erase i) k).image (fun S => -(∑ x ∈ S, v x))
    have hb : banned.card < (univ : Finset G).card := by
      rw [card_univ]
      exact card_image_le.trans_lt (h i)
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hb
    refine ⟨Function.update v i z, ?_⟩
    intro S hs j hj hc he
    by_cases hi : i ∈ S
    · exfalso
      have ht : 0 < S.card := card_pos.mpr ⟨_, hi⟩
      have hm : S.erase i ∈ bad (univ.erase i) k := by
        apply mem_biUnion.mpr
        refine ⟨j-1, mem_range.mpr (by omega), mem_powersetCard.mpr
          ⟨erase_subset_erase _ (subset_univ _), ?_⟩⟩
        rw [card_erase_of_mem hi]
        omega
      rw [← sum_erase_add _ _ hi, sum_update _ _ _ (notMem_erase _ _),
        Function.update_self] at he
      exact hz (mem_image.mpr ⟨S.erase i, hm, (eq_neg_of_add_eq_zero_right he).symm⟩)
    · rw [sum_update _ _ _ hi] at he
      apply hv S _ j hj hc he
      intro x hx
      rcases mem_insert.mp (hs hx) with hxi|hx'
      · exact (hi (hxi ▸ hx)).elim
      · exact hx'

/-- Every such labeling excludes binary zero sums up to the given layer. -/
theorem safe_of_bad
    (h : ∀ i : Fin n, (bad (univ.erase i) k).card < Fintype.card G) :
    ∃ v : Fin n → G, Safe 2 k v := by
  obtain ⟨v, hv⟩ := avoid h univ
  refine ⟨v, ?_⟩
  intro j hj m cap ht hz x
  let S := univ.filter (fun i => m i = 1)
  have hc : S.card = j * 2 := by
    rw [← ht]
    trans ∑ i, if m i = 1 then 1 else 0
    · simp [S]
    apply sum_congr rfl
    intro i _
    have := cap i
    split <;> omega
  have he : (∑ i ∈ S, v i) = 0 := by
    rw [← hz, sum_filter]
    apply sum_congr rfl
    intro i _
    have := cap i
    by_cases hi : m i = 1
    · simp [hi]
    · simp [show m i = 0 by omega]
  have hs := hv S (subset_univ _) j hj hc he
  have hx : x ∉ S := by simp [hs]
  simp [S] at hx
  have := cap x
  omega

/-- An exact odd-subset sum suffices as the greedy threshold. -/
theorem greedy (h : (∑ j ∈ Finset.range k, (n-1).choose (2*j+1)) < 2^r) :
    ∃ v : Fin n → (Fin r → ZMod 2), Safe 2 k v := by
  apply safe_of_bad
  intro i
  apply (bad_sum _ _).trans_lt
  simpa [card_erase_of_mem (mem_univ i), Fintype.card_fun, ZMod.card] using h

/-- A product of two adjacent binomial coefficients suffices. -/
theorem product (hn : 2*k ≤ n) (h : (n-1).choose k * (n-1).choose (k-1) < 2^r) :
    ∃ v : Fin n → (Fin r → ZMod 2), Safe 2 k v := by
  apply safe_of_bad
  intro i
  have hc : (univ.erase i).card = n-1 := by simp [card_erase_of_mem (mem_univ i)]
  apply (bad_product _ (by omega)).trans_lt
  simpa only [hc, Fintype.card_fun, ZMod.card, Fintype.card_fin] using h

/-- A simpler sufficient threshold with a quarter of the square. -/
theorem quarter (hk : 1 ≤ k) (hn : 2*k ≤ n) (hr : (n.choose k)^2 < 4*2^r) :
    ∃ v : Fin n → (Fin r → ZMod 2), Safe 2 k v := by
  apply product hn
  have hp : n.choose k = (n-1).choose (k-1) + (n-1).choose k := by
    have he := Nat.choose_succ_succ (n-1) (k-1)
    rwa [show (n-1).succ = n by omega, show (k-1).succ = k by omega] at he
  rw [hp] at hr
  nlinarith [sq_nonneg ((n-1).choose (k-1) - ((n-1).choose k : ℤ))]

theorem square (hk : 1 ≤ k) (hn : 2*k ≤ n) (hr : (n.choose k)^2 < 2^r) :
    ∃ v : Fin n → (Fin r → ZMod 2), Safe 2 k v :=
  quarter hk hn (by omega)

assert_kernel_only bad_sum
assert_kernel_only bad_product
assert_kernel_only avoid
assert_kernel_only safe_of_bad
assert_kernel_only greedy
assert_kernel_only product
assert_kernel_only quarter
assert_kernel_only square

end EmptySimplexBinary
