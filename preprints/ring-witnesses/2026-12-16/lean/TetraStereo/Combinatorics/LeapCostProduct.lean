import TetraStereo.Combinatorics.LeapCostGeometry

/-! # Exact minimum cost for an arbitrary infinite supply of surviving primes -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
open Nat Finset

variable {S : Set ℕ} {q : ℕ → ℕ} (inc : StrictMono q)
    (enumerate : Set.range q = {p : ℕ | p.Prime ∧ p ∈ S})

def prefixProduct (q : ℕ → ℕ) (m : ℕ) : ℕ := ∏ i ∈ range m, q i

include inc in
theorem prefix_lower {P : Finset ℕ} (pr : ∀ p ∈ P, p ∈ Set.range q) {m : ℕ}
    (sz : m ≤ P.card) (pos : ∀ i, 0 < q i) : prefixProduct q m ≤ ∏ p ∈ P, p := by
  induction m generalizing P with
  | zero =>
    rw [prefixProduct,range_zero,prod_empty]
    change 0 < ∏ p ∈ P, p
    apply Finset.prod_pos
    intro p hp
    obtain ⟨i,rfl⟩ := pr p hp
    exact pos i
  | succ m ih =>
    obtain ⟨p,hp,b⟩ : ∃ p ∈ P, q m ≤ p := by
      by_contra! h
      have sub : P ⊆ (range m).image q := by
        intro p hP
        obtain ⟨i,rfl⟩ := pr p hP
        exact mem_image.mpr ⟨i,mem_range.mpr (inc.lt_iff_lt.mp (h _ hP)),rfl⟩
      have l := (card_le_card sub).trans card_image_le
      rw [card_range] at l
      omega
    have s : m ≤ (P.erase p).card := by rw [card_erase_of_mem hp]; omega
    have a := ih (fun x hx => pr x (mem_of_mem_erase hx)) s
    rw [prefixProduct,prod_range_succ,← prod_erase_mul P (fun x => x) hp]
    exact Nat.mul_le_mul a b

include inc enumerate in
theorem minimum_cost {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {n | Eligible S m n} (prefixProduct q m) := by
  have u (i) : (q i).Prime ∧ q i ∈ S := by
    have a : q i ∈ Set.range q := ⟨i,rfl⟩
    rwa [enumerate] at a
  have pr : ∀ p ∈ (range m).image q, p.Prime := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (u i).1
  have fac : (prefixProduct q m).primeFactors = (range m).image q := by
    simpa only [prod_image inc.injective.injOn,prefixProduct] using primeFactors_prod pr
  have c : (prefixProduct q m).primeFactors.card = m := by
    rw [fac,card_image_of_injective _ inc.injective,card_range]
  have hn : 3 ≤ prefixProduct q m :=
    (product_large hm).trans ((least_product (by omega : 0 < m)).2 c.ge)
  letI : NeZero (prefixProduct q m) := ⟨by omega⟩
  constructor
  · have sub : ∀ p ∈ (prefixProduct q m).primeFactors, p ∈ S := by
      rw [fac]
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (u i).2
    simpa only [c] using realize_cost hn sub
  · intro n (h : Eligible S m n)
    obtain ⟨P,sub,sz,ok⟩ := need_primes h
    have enumP : ∀ p ∈ P, p ∈ Set.range q := by
      rw [enumerate]
      exact fun p hp => ⟨prime_of_mem_primeFactors (sub hp),ok p hp⟩
    apply (prefix_lower inc enumP sz (fun i => (u i).1.pos)).trans
    exact Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 3) h.1)
      ((Finset.prod_dvd_prod_of_subset _ _ id sub).trans (prod_primeFactors_dvd n))

theorem unrestricted_cost {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {n | Eligible Set.univ m n} (firstProduct m) := by
  have e : Set.range (nth Nat.Prime) = {p : ℕ | p.Prime ∧ p ∈ (Set.univ : Set ℕ)} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_univ,and_true]
    constructor
    · rintro ⟨i,rfl⟩
      exact nth_mem_of_infinite infinite_setOf_prime i
    · intro hp
      exact ⟨_,nth_count hp⟩
  exact minimum_cost (nth_strictMono infinite_setOf_prime) e hm

assert_kernel_only prefix_lower
assert_kernel_only minimum_cost
assert_kernel_only unrestricted_cost
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
