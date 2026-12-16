import TetraStereo.KernelOnly
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree

/-!
# Least modulus with a prescribed number of prime divisors

For positive rank, the smallest natural number with at least that many
distinct prime factors is the product of the corresponding initial primes.
The case of rank zero needs a positive modulus because `0.primeFactors = ∅`.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve

open Nat Finset

/-- The first `r` primes, starting at `Nat.nth Nat.Prime 0 = 2`. -/
noncomputable def firstProduct (r : ℕ) : ℕ := ∏ i ∈ range r, nth Nat.Prime i

theorem firstProduct_factors (r : ℕ) :
    (firstProduct r).primeFactors = (range r).image (nth Nat.Prime) := by
  have inj := (nth_strictMono infinite_setOf_prime).injective
  have h : ∀ p ∈ (range r).image (nth Nat.Prime), p.Prime := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact nth_mem_of_infinite infinite_setOf_prime i
  simpa only [prod_image inj.injOn,firstProduct] using primeFactors_prod h

theorem firstProduct_card (r : ℕ) : (firstProduct r).primeFactors.card = r := by
  rw [firstProduct_factors,card_image_of_injective _ (nth_strictMono infinite_setOf_prime).injective,
    card_range]

theorem firstProduct_pos (r : ℕ) : 0 < firstProduct r :=
  Finset.prod_pos (fun i _ => (nth_mem_of_infinite infinite_setOf_prime i).pos)

/-- Among any `r+1` distinct primes, at least one has index at least `r`.
Removing such a factor gives the induction step without sorting the set. -/
theorem firstProduct_le {s : Finset ℕ} (pr : ∀ p ∈ s, p.Prime)
    {r : ℕ} (size : r ≤ s.card) : firstProduct r ≤ ∏ p ∈ s, p := by
  induction r generalizing s with
  | zero =>
    rw [firstProduct,range_zero,prod_empty]
    exact Finset.prod_pos fun p h => (pr p h).pos
  | succ r ih =>
    obtain ⟨p,hp,lower⟩ : ∃ p ∈ s, nth Nat.Prime r ≤ p := by
      by_contra! small
      have sub : s ⊆ (range (nth Nat.Prime r)).filter Nat.Prime :=
        fun q h => mem_filter.mpr ⟨mem_range.mpr (small q h),pr q h⟩
      have c := Finset.card_le_card sub
      rw [← count_eq_card_filter_range,count_nth_of_infinite infinite_setOf_prime] at c
      exact (Nat.not_succ_le_self r) (size.trans c)
    have size' : r ≤ (s.erase p).card := by
      rw [card_erase_of_mem hp]
      omega
    have prev := ih (fun q h => pr q (mem_of_mem_erase h)) size'
    rw [firstProduct,prod_range_succ,← prod_erase_mul s (fun q => q) hp]
    exact Nat.mul_le_mul prev lower

theorem least_positive (r : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ r ≤ n.primeFactors.card} (firstProduct r) := by
  refine ⟨⟨firstProduct_pos r,(firstProduct_card r).ge⟩,?_⟩
  intro n hn
  exact (firstProduct_le (fun _ h => prime_of_mem_primeFactors h) hn.2).trans
    (Nat.le_of_dvd hn.1 (prod_primeFactors_dvd n))

theorem least_product {r : ℕ} (hr : 0 < r) :
    IsLeast {n : ℕ | r ≤ n.primeFactors.card} (firstProduct r) := by
  refine ⟨(firstProduct_card r).ge,?_⟩
  intro n hn
  change r ≤ n.primeFactors.card at hn
  have pos : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at hn
    omega)
  exact (least_positive r).2 ⟨pos,hn⟩

theorem firstProduct_two : firstProduct 2 = 6 := by
  simp [firstProduct,prod_range_succ]

theorem firstProduct_three : firstProduct 3 = 30 := by
  simp [firstProduct,prod_range_succ]

theorem product_large {r : ℕ} (hr : 2 ≤ r) : 3 ≤ firstProduct r := by
  have h : firstProduct 2 ≤ firstProduct r :=
    (least_product (by decide : 0 < 2)).2 (hr.trans (firstProduct_card r).ge)
  rw [firstProduct_two] at h
  exact (by decide : 3 ≤ 6).trans h

assert_kernel_only firstProduct_factors
assert_kernel_only firstProduct_card
assert_kernel_only firstProduct_pos
assert_kernel_only firstProduct_le
assert_kernel_only least_positive
assert_kernel_only least_product
assert_kernel_only firstProduct_two
assert_kernel_only firstProduct_three
assert_kernel_only product_large
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
