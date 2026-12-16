import TetraStereo.KernelOnly
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Exact multiplicities of divisibility patterns on a cycle

An observation specifies which prime witnesses must accept its shift. Over
one period of the squarefree kernel, a pattern is one gcd class. Euler's
totient counts that class. The full ring repeats each class equally often,
and excluding the identity removes one shift from the all-primes class.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve

open Nat Finset

variable {m n k : ℕ} {D : Finset ℕ}

/-- Which of the ring's prime addresses accept shift `k`? -/
def support (n k : ℕ) := n.primeFactors.filter fun p => p ∣ k

/-- The nonidentity residues giving one prescribed pattern. -/
def codesFor (n : ℕ) (D : Finset ℕ) :=
  ((range n).erase 0).filter fun k => support n k = D

/-- Capacity is defined for subsets of the ring's prime divisors. -/
def capacity (n : ℕ) (D : Finset ℕ) :=
  (n / ∏ p ∈ n.primeFactors, p) * (∏ p ∈ n.primeFactors \ D, (p - 1)) -
    (if D = n.primeFactors then 1 else 0)

theorem mem_codesFor :
    k ∈ codesFor n D ↔ 0 < k ∧ k < n ∧ support n k = D := by
  simp only [codesFor,mem_filter,mem_erase,mem_range,Nat.pos_iff_ne_zero,and_assoc]

private theorem gcd_support (n k : ℕ) :
    Nat.gcd (∏ p ∈ n.primeFactors, p) k = ∏ p ∈ support n k, p := by
  have sub : support n k ⊆ n.primeFactors := filter_subset _ _
  have cop : Coprime (∏ p ∈ n.primeFactors \ support n k, p) k := by
    apply coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact (prime_of_mem_primeFactors a).coprime_iff_not_dvd.mpr
      fun h => b (mem_filter.mpr ⟨a,h⟩)
  have dv : (∏ p ∈ support n k, p) ∣ k := by
    by_cases hk : k = 0
    · rw [hk]; exact dvd_zero _
    have b : support n k ⊆ k.primeFactors := by
      intro p hp
      obtain ⟨a,d⟩ := mem_filter.mp hp
      exact mem_primeFactors.mpr ⟨prime_of_mem_primeFactors a,d,hk⟩
    exact (prod_dvd_prod_of_subset _ _ id b).trans (prod_primeFactors_dvd k)
  simpa only [prod_sdiff sub] using gcd_mul_of_coprime_of_dvd cop dv

theorem support_eq_iff (hD : D ⊆ n.primeFactors) :
    support n k = D ↔ Nat.gcd (∏ p ∈ n.primeFactors, p) k = ∏ p ∈ D, p := by
  rw [gcd_support]
  constructor
  · intro h
    rw [h]
  intro e
  have g := congrArg primeFactors e
  have pr : ∀ p ∈ support n k, Nat.Prime p :=
    fun _ hp => prime_of_mem_primeFactors (mem_filter.mp hp).1
  rw [primeFactors_prod pr,
    primeFactors_prod (fun p hp => prime_of_mem_primeFactors (hD hp))] at g
  exact g

private theorem gcd_blocks (r d b : ℕ) :
    ((range (b*r)).filter fun x => Nat.gcd r x = d).card =
      b * ((range r).filter fun x => Nat.gcd r x = d).card := by
  simp only [← count_eq_card_filter_range]
  induction b with
  | zero => simp
  | succ b ih => simp only [succ_mul, count_add', gcd_add_self_right, ih]

private theorem squarefree_count {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) :
    totient (∏ p ∈ P, p) = ∏ p ∈ P, (p-1) := by
  have pos : 0 < ∏ p ∈ P, p := prod_pos fun p hp => (pr _ hp).pos
  rw [totient_eq_div_primeFactors_mul,primeFactors_prod pr,Nat.div_self pos,one_mul]

private theorem block_count (hD : D ⊆ n.primeFactors) :
    ((range n).filter fun k => support n k = D).card =
      (n / ∏ p ∈ n.primeFactors, p) * (∏ p ∈ n.primeFactors \ D, (p - 1)) := by
  let r := ∏ p ∈ n.primeFactors, p
  let d := ∏ p ∈ D, p
  have hd : d ∣ r := prod_dvd_prod_of_subset _ _ id hD
  have eq : r / d = ∏ p ∈ n.primeFactors \ D, p := by
    exact Nat.div_eq_of_eq_mul_left (prod_pos fun p hp => pos_of_mem_primeFactors (hD hp))
      (prod_sdiff hD).symm
  have blocks := gcd_blocks r d (n/r)
  rw [Nat.div_mul_cancel (show r ∣ n from prod_primeFactors_dvd n),
    ← totient_div_of_dvd hd, eq,
    squarefree_count (fun p hp => prime_of_mem_primeFactors (mem_sdiff.mp hp).1)] at blocks
  simp_rw [support_eq_iff hD]
  exact blocks

/-- The exact number of distinct nonidentity shifts with the given pattern. -/
theorem card_codesFor (hn : 0 < n) (hD : D ⊆ n.primeFactors) :
    (codesFor n D).card = capacity n D := by
  rw [codesFor,filter_erase,card_erase_eq_ite,block_count hD,capacity]
  have z : support n 0 = n.primeFactors := by simp [support]
  simp only [mem_filter,mem_range,hn,z,true_and]
  by_cases e : D = n.primeFactors
  · simp [e]
  simp [e,Ne.symm e]

assert_kernel_only mem_codesFor
assert_kernel_only support_eq_iff
assert_kernel_only card_codesFor


/-- The capacity inequalities are sufficient as well as necessary. Distinct
patterns occupy disjoint classes, so an injection can be chosen separately
for each repeated observation pattern. -/
theorem assign_iff (hn : 0 < n) (f : Fin m → Finset ℕ) (hf : ∀ i, f i ⊆ n.primeFactors) :
    (∃ k : Fin m → ℕ, Function.Injective k ∧
      ∀ i, 0 < k i ∧ k i < n ∧ support n (k i) = f i) ↔
    ∀ D ⊆ n.primeFactors, (univ.filter fun i => f i = D).card ≤ capacity n D := by
  constructor
  · rintro ⟨k,inj,h⟩ D hD
    rw [← card_codesFor hn hD]
    refine card_le_card_of_injOn k (fun i hi => ?_) inj.injOn
    change i ∈ univ.filter (fun j => f j = D) at hi
    change k i ∈ codesFor n D
    rw [← (mem_filter.mp hi).2]
    exact mem_codesFor.mpr (h i)
  intro cap
  let fiber (D : Finset ℕ) := univ.filter fun i => f i = D
  have embed (D : Finset ℕ) (hD : D ⊆ n.primeFactors) :
      ∃ e : ↥(fiber D) ↪ ℕ, Set.range e ⊆ (codesFor n D : Set ℕ) := by
    apply Function.Embedding.exists_of_card_le_finset
    rw [Fintype.card_coe,card_codesFor hn hD]
    exact cap D hD
  choose e he using embed
  let index (i : Fin m) : ↥(fiber (f i)) := ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩
  let k (i : Fin m) := e (f i) (hf i) (index i)
  have valid (i : Fin m) : 0 < k i ∧ k i < n ∧ support n (k i) = f i :=
    mem_codesFor.mp (he (f i) (hf i) ⟨index i,rfl⟩)
  refine ⟨k,?_,valid⟩
  intro i j eq
  have same := (valid i).2.2.symm.trans ((congrArg (support n) eq).trans (valid j).2.2)
  have atD (D : Finset ℕ) (hD : D ⊆ n.primeFactors) (a : f i = D) :
      k i = e D hD ⟨i,mem_filter.mpr ⟨mem_univ i,a⟩⟩ := by
    subst D
    rfl
  have b := atD (f j) (hf j) same
  exact congrArg Subtype.val ((e (f j) (hf j)).injective (b.symm.trans eq))

assert_kernel_only assign_iff

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
