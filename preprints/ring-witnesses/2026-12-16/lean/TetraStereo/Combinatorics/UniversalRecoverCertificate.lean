import TetraStereo.Combinatorics.UniversalRecoverEvery
import Mathlib.Data.Nat.PrimeFin

/-! # The asymmetric cost of witnessing the presence or absence of rotational symmetry -/
namespace TetraStereo.Combinatorics.Universal.Recover


open Finset
variable {n r : ℕ} {x : ℕ → Bool}

theorem maximal_competitor (hn : 0 < n) (rn : r ∣ n) (ne : n ≠ r) :
    ∃ a ∈ n.primeFactors, r ∣ n / a := by
  have eq := Nat.mul_div_cancel' rn
  have h : n/r ≠ 1 := by
    intro e
    rw [e,mul_one] at eq
    exact ne eq.symm
  obtain ⟨a,pr,b⟩ := Nat.exists_prime_and_dvd h
  have an := b.trans (Nat.div_dvd_of_dvd rn)
  refine ⟨a,pr.mem_primeFactors an hn.ne',?_⟩
  obtain ⟨c,e⟩ := b
  rw [e,← mul_assoc,mul_comm r a,mul_assoc] at eq
  exact ⟨c,by rw [← eq,Nat.mul_div_cancel_left _ pr.pos]⟩

theorem short_transcript (h : Primitive n x) :
    ∃ S ⊆ range n, S.card ≤ 2 * n.primeFactors.card ∧ Certifies n n x S := by
  have big := h.1.large
  have hn : 0 < n := by omega
  have pair (a : ℕ) (ha : a ∈ n.primeFactors) :
      ∃ i : ℕ, x (i%n) ≠ x ((i+n/a)%n) := by
    by_contra! same
    have dv := h.2 (n/a) (fun i => by rw [h.1.1 (i+n/a),h.1.1 i, same i])
    obtain ⟨pr,dv',_⟩ := Nat.mem_primeFactors.mp ha
    exact (Nat.div_lt_self hn pr.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn dv') pr.pos) dv)
  choose! i hi using pair
  let f := fun a => i a % n
  let g := fun a => (i a + n/a) % n
  let S := n.primeFactors.image f ∪ n.primeFactors.image g
  refine ⟨S,?_,?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with b | b <;>
      obtain ⟨p,_,rfl⟩ := mem_image.mp b <;> exact mem_range.mpr (Nat.mod_lt _ hn)
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  intro r rn y yr agree
  by_contra ne
  obtain ⟨a,ha,dv⟩ := maximal_competitor hn rn ne
  have read (j : ℕ) (hj : j%n ∈ S) : x (j%n) = y j := by
    rw [agree _ hj,yr.1.1 (j%n),Nat.mod_mod_of_dvd _ rn,← yr.1.1 j]
  apply hi a ha
  rw [read (i a) (mem_union_left _ (mem_image_of_mem f ha)),
    read (i a+n/a) (mem_union_right _ (mem_image_of_mem g ha)),yr.1.shift dv]

theorem short_210 (h : Primitive 210 x) :
    ∃ S ⊆ range 210, S.card ≤ 8 ∧ Certifies 210 210 x S := by
  obtain ⟨S,hS,b,c⟩ := short_transcript h
  have f : Nat.primeFactors 210 ⊆ ({2,3,5,7} : Finset ℕ) := by
    intro p hp
    obtain ⟨a,r,_⟩ := Nat.mem_primeFactors.mp hp
    simpa using prime_210 a r
  exact ⟨S,hS,b.trans ((Nat.mul_le_mul_left 2 (card_le_card f)).trans (by decide)),c⟩

assert_kernel_only maximal_competitor
assert_kernel_only short_transcript
assert_kernel_only short_210
end TetraStereo.Combinatorics.Universal.Recover
