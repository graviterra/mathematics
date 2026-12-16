import TetraStereo.Combinatorics.LeapEventSites

/-! # Passing from a finite collection of candidate primes to its product -/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual

open Finset Sparse

variable {P : Finset ℕ} {N m d : ℕ}

def base (P : Finset ℕ) := ∏ r ∈ P, r

def Supported (P : Finset ℕ) (N : ℕ) := ∀ r : ℕ, r.Prime → (r ∈ P ↔ r ∣ N)

def Realized (P : Finset ℕ) (d m : ℕ) := ∃ N, Supported P N ∧ OnRing N d m

theorem supported_base (pr : ∀ r ∈ P, Nat.Prime r) :
    0 < base P ∧ Supported P (base P) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨by simp [base],?_⟩
    intro r hr
    simp [base,hr.not_dvd_one]
  | @insert a T ne ih =>
    have ha := pr a (mem_insert_self _ _)
    obtain ⟨pos,h⟩ := ih (fun r hr => pr r (mem_insert_of_mem hr))
    have e : base (insert a T) = a * base T := prod_insert ne
    rw [e]
    refine ⟨Nat.mul_pos ha.pos pos,?_⟩
    intro r hr
    rw [mem_insert,hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr ha,h r hr]

theorem same_iff (pr : ∀ r ∈ P, Nat.Prime r) : Supported P N ↔ SamePrimes (base P) N := by
  have h := (supported_base pr).2
  exact ⟨fun a r hr => (h r hr).symm.trans (a r hr),
    fun a r hr => (h r hr).trans (a r hr)⟩

theorem realized_iff (pr : ∀ r ∈ P, Nat.Prime r) :
    Realized P d m ↔ Expandable (base P) d m := by
  simp only [Realized,Expandable,same_iff pr]

theorem two_largest (pr : ∀ r ∈ P, Nat.Prime r) (count : 3 ≤ P.card) :
    ∃ p ∈ P, ∃ q ∈ P, 3 ≤ p ∧ TopPair (base P) p q := by
  have h := (supported_base pr).2
  have non := card_pos.mp (show 0 < P.card by omega)
  let q := P.max' non
  have hq : q ∈ P := max'_mem P non
  have big : 1 < (P.erase q).card := by rw [card_erase_of_mem hq]; omega
  have non' := card_pos.mp (show 0 < (P.erase q).card by omega)
  let p := (P.erase q).max' non'
  have hp : p ∈ P.erase q := max'_mem _ non'
  have pm := (mem_erase.mp hp).2
  obtain ⟨r,hr,ne⟩ := exists_mem_ne big p
  have le : r ≤ p := le_max' _ _ hr
  have := (pr r (mem_erase.mp hr).2).two_le
  refine ⟨p,pm,q,hq,by omega,pr p pm,pr q hq,(h p (pr p pm)).mp pm,
    (h q (pr q hq)).mp hq,lt_max'_of_mem_erase_max' _ _ hp,?_⟩
  intro s hs sn ns
  exact le_max' (P.erase q) s (mem_erase.mpr ⟨ns,(h s hs).mpr sn⟩)

assert_kernel_only supported_base
assert_kernel_only same_iff
assert_kernel_only realized_iff
assert_kernel_only two_largest

end TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual
