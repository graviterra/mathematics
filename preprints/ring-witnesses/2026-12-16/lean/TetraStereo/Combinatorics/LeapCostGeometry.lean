import TetraStereo.Combinatorics.UniversalNerveLeast
import TetraStereo.Combinatorics.UniversalExchangeUnitCover

/-! # Geometric failures whose surviving primes are prescribed

After any one request is deleted every surviving prime must belong to S.
The original request must fail from every placement. The others have actual
paths with one common starting placement for each deletion.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
open Nat Finset

def survivor (n : ℕ) (K : Finset ℕ) (p : ℕ) : Prop :=
  p ∈ n.primeFactors ∧ ∀ k ∈ K, p ∣ k

def Eligible (S : Set ℕ) (m n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ K : Finset ℕ, K.card = m ∧
    (∀ k ∈ K, 0 < k ∧ k < n) ∧
    ¬ realizes n (admissible n) K ∧
    ∀ k ∈ K, realizes n (admissible n) (K.erase k) ∧
      ∀ p, survivor n (K.erase k) p → p ∈ S

variable {n : ℕ} [NeZero n]

theorem surviving (hn : 3 ≤ n) (K : Finset ℕ) :
    realizes n (admissible n) K ↔ ∃ p, survivor n K p := by
  rw [exact_criterion hn,Prime.not_coprime_iff_dvd]
  simp only [survivor,mem_primeFactors,dvd_setGcd_iff,Finset.mem_coe,and_assoc]
  exact exists_congr fun _ => ⟨fun ⟨a,b,c⟩ => ⟨a,b,NeZero.ne n,c⟩,
    fun ⟨a,b,_,c⟩ => ⟨a,b,c⟩⟩

variable {m : ℕ} {S : Set ℕ}

omit [NeZero n] in
/-- A prime surviving two different deletions would survive the entire list. -/
theorem need_primes (h : Eligible S m n) :
    ∃ P ⊆ n.primeFactors, m ≤ P.card ∧ ∀ p ∈ P, p ∈ S := by
  classical
  obtain ⟨hn,K,size,_,bad,good⟩ := h
  letI : NeZero n := ⟨by omega⟩
  let P := n.primeFactors.filter (· ∈ S)
  have pick (i : ↥K) : ∃ p : ↥P, survivor n (K.erase i.val) p.val := by
    obtain ⟨ok,hs⟩ := good i.val i.property
    obtain ⟨p,hp⟩ := (surviving hn _).mp ok
    exact ⟨⟨p,mem_filter.mpr ⟨hp.1,hs _ hp⟩⟩,hp⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply bad
    refine (surviving hn _).mpr ⟨_,(hf i).1,fun k hk => ?_⟩
    by_cases e : k = i.val
    · rw [eq]
      exact (hf j).2 k (mem_erase.mpr ⟨e ▸ fun e' => ne (Subtype.ext e'),hk⟩)
    · exact (hf i).2 k (mem_erase.mpr ⟨e,hk⟩)
  have c := Fintype.card_le_of_injective f inj
  refine ⟨P,filter_subset _ _,?_, fun _ hp => (mem_filter.mp hp).2⟩
  simpa only [Fintype.card_coe,size] using c

theorem realize_cost (hn : 3 ≤ n) (sub : ∀ p ∈ n.primeFactors, p ∈ S) :
    Eligible S n.primeFactors.card n := by
  have eq := obstruction_sharp hn (Finset.Subset.refl (obstructions n))
  refine ⟨hn,obstructions n,obstruction_size,?_,fun yes => (eq.mp yes) rfl,?_⟩
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have pr := prime_of_mem_primeFactors hp
    refine ⟨ordCompl_pos p (NeZero.ne n),lt_of_le_of_ne
      (Nat.le_of_dvd (NeZero.pos n) (ordCompl_dvd n p)) ?_⟩
    intro e
    exact not_dvd_ordCompl pr (NeZero.ne n) (e.symm ▸ dvd_of_mem_primeFactors hp)
  · intro k hk
    exact ⟨(obstruction_sharp hn (erase_subset _ _)).mpr (erase_ssubset hk).ne,
      fun p h => sub p h.1⟩

assert_kernel_only surviving
assert_kernel_only need_primes
assert_kernel_only realize_cost
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
