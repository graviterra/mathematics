import TetraStereo.Combinatorics.UniversalNerveMulti

/-!
# A sharp obstruction from the complements of all q-subsets

The product of the primes outside P misses precisely P among the prime
divisors of n. These products give distinct nonidentity shifts when q > 0.
If q is smaller than the number of primes, the whole list needs exactly
q + 1 placements, but q suffice after any single deletion.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
open Nat

def complementShift (n : ℕ) (P : Finset ℕ) := product (n.primeFactors \ P)

def critical (n q : ℕ) :=
  (n.primeFactors.powersetCard q).image (complementShift n)

variable {n q : ℕ} {P : Finset ℕ}

theorem missed_complement (h : P ⊆ n.primeFactors) :
    missed n (complementShift n P) = P := by
  have primes : ∀ p ∈ n.primeFactors \ P, p.Prime :=
    fun _ b => prime_of_mem_primeFactors (Finset.mem_sdiff.mp b).1
  ext p
  rw [missed,Finset.mem_filter,complementShift]
  by_cases a : p ∈ n.primeFactors
  · rw [product_iff primes (prime_of_mem_primeFactors a),Finset.mem_sdiff]
    simp [a]
  exact iff_of_false (fun w => a w.1) (fun w => a (h w))

theorem critical_size (n q : ℕ) :
    (critical n q).card = n.primeFactors.card.choose q := by
  unfold critical
  rw [← Finset.card_powersetCard]
  apply Finset.card_image_iff.mpr
  intro A ha B hb e
  rw [Finset.mem_coe] at ha hb
  have c := congrArg (missed n) e
  rwa [missed_complement (Finset.mem_powersetCard.mp ha).1,
    missed_complement (Finset.mem_powersetCard.mp hb).1] at c

/-- Actual distinct residues are needed, even when n has repeated factors. -/
theorem critical_range (hq : 0 < q) {k : ℕ} (hk : k ∈ critical n q) :
    0 < k ∧ k < n := by
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ha
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have dz : complementShift n A ∣ n := code_divides (prod_primeFactors_dvd n) _
  obtain ⟨_,pn,ne⟩ := mem_primeFactors.mp (sub hp)
  have m : p ∈ missed n (complementShift n A) := by rwa [missed_complement sub]
  have diff : complementShift n A ≠ n := fun e => (Finset.mem_filter.mp m).2 (e.symm ▸ pn)
  exact ⟨product_pos fun _ h => prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1,
    lt_of_le_of_ne (le_of_dvd (Nat.pos_of_ne_zero ne) dz) diff⟩

variable [NeZero n] (hn : 3 ≤ n) (hq : q ≤ n.primeFactors.card)

include hn hq

theorem critical_iff {S : Finset ℕ} (sub : S ⊆ critical n q) :
    Multi n q S ↔ S ≠ critical n q := by
  constructor
  · rintro good rfl
    apply (multi_failure hn hq _).mpr _ good
    intro P hp
    refine ⟨_,Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp),?_⟩
    rw [missed_complement (Finset.mem_powersetCard.mp hp).1]
  intro ne
  obtain ⟨k,hk,nk⟩ := Finset.exists_of_ssubset (show S ⊂ critical n q from
    ⟨sub,fun b => ne (Finset.Subset.antisymm sub b)⟩)
  obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hk
  refine (multi_candidates hn hq _).mpr ⟨P,hp,?_⟩
  intro j hj miss
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp (sub (Finset.mem_coe.mp hj))
  rw [missed_complement (Finset.mem_powersetCard.mp ha).1] at miss
  have eq : P = A := Finset.eq_of_subset_of_card_le miss (by
    rw [(Finset.mem_powersetCard.mp hp).2,(Finset.mem_powersetCard.mp ha).2])
  exact nk (eq.symm ▸ Finset.mem_coe.mp hj)

theorem critical_failure : MinimalFailure n q (critical n q) :=
  ⟨fun h => ((critical_iff hn hq (Finset.Subset.refl _)).mp h) rfl,
    fun _ h => (critical_iff hn hq h.1).mpr (fun e => h.2 (e.ge))⟩

/-- The sharp maximum over all finite inclusion-minimal failures. -/
theorem multi_max :
    IsGreatest {r : ℕ | ∃ S, MinimalFailure n q S ∧ S.card = r}
      (n.primeFactors.card.choose q) := by
  refine ⟨⟨_,critical_failure hn hq,critical_size n q⟩,?_⟩
  rintro _ ⟨S,h,rfl⟩
  exact multi_bound hn hq h

omit hq in
theorem critical_min (lt : q < n.primeFactors.card) :
    IsLeast {r : ℕ | Multi n r (critical n q)} (q+1) := by
  constructor
  · obtain ⟨P,hp,sz⟩ := Finset.exists_subset_card_eq (show q+1 ≤ n.primeFactors.card from lt)
    refine (multi_candidates hn lt _).mpr ⟨P,Finset.mem_powersetCard.mpr ⟨hp,sz⟩,?_⟩
    intro k hk miss
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
    obtain ⟨sub,c⟩ := Finset.mem_powersetCard.mp ha
    rw [missed_complement sub] at miss
    have := Finset.card_le_card miss
    omega
  intro r hr
  by_contra! l
  obtain ⟨X,small,ok⟩ := hr
  exact (critical_failure hn lt.le).1 ⟨X,by omega,ok⟩

assert_kernel_only missed_complement
assert_kernel_only critical_size
assert_kernel_only critical_range
assert_kernel_only critical_iff
assert_kernel_only critical_failure
assert_kernel_only multi_max
assert_kernel_only critical_min

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
