import TetraStereo.Combinatorics.TwoExpose

/-! # Simultaneous nonvanishing outside a maximal support

If a new marker needs to be separated, multiply its separating reading
by an integer larger than every previous absolute reading before adding.
Vanishing of the sum then requires both readings to be zero.
The separating form need not have the same sign at different markers.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}

theorem pair_expose_family {ι : Type} [Fintype ι]
    {A : ι → Finset (Fin n)} {q : ι → Fin 5 → ℤ}
    (hf : Peak b F) (rep : ∀ i, Represents b (A i) (q i)) :
    ∃ (a : ℤ) (u : Fin 5 → ℤ),
      (∀ i ∈ F, a + ∑ j, u j * b j i = 0) ∧
      (∀ i, ¬ A i ⊆ F → a + ∑ j, u j * q i j ≠ 0) := by
  obtain ⟨z,hz⟩ := hf.1
  suffices h : ∀ S : Finset ι, ∃ (a : ℤ) (u : Fin 5 → ℤ),
      (∀ i ∈ F, a + ∑ j, u j * b j i = 0) ∧
      (∀ i ∈ S, ¬ A i ⊆ F → a + ∑ j, u j * q i j ≠ 0) by
    simpa using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,u,zero,sep⟩ := ih
    by_cases hi : A i ⊆ F
    · refine ⟨a,u,zero,?_⟩
      intro l hl h
      rcases mem_insert.mp hl with rfl | mem
      · exact (h hi).elim
      exact sep l mem h
    obtain ⟨c,v,zero',pos,_⟩ := expose hf hz (rep i) (rep i) hi hi
    let r (l : ι) := a + ∑ j, u j * q l j
    let t := (∑ l, (r l).natAbs) + 1
    have eq (x : Fin 5 → ℤ) :
        a + (t : ℤ) * c + ∑ j, (u j + (t : ℤ) * v j) * x j =
        (a + ∑ j, u j * x j) + (t : ℤ) * (c + ∑ j, v j * x j) := by
      simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
      ring
    refine ⟨a + (t : ℤ) * c,fun j => u j + (t : ℤ) * v j,?_,?_⟩
    · intro k hk
      rw [eq (fun j => b j k),zero k hk,zero' k hk,mul_zero,zero_add]
    intro l hl out van
    rw [eq (q l)] at van
    have le : (r l).natAbs < t := Nat.lt_succ_of_le
      (single_le_sum (f := fun k => (r k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ _))
    have div : (t : ℤ) ∣ r l := by
      refine ⟨-(c + ∑ j, v j * q l j),?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left van
    have old : r l = 0 := by
      by_contra ne
      exact le.not_ge (by simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero div ne)
    rcases mem_insert.mp hl with rfl | mem
    · unfold r at old
      rw [old,zero_add] at van
      have nt : (t : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt le))
      exact mul_ne_zero nt pos.ne' van
    exact sep l mem out old

theorem pair_expose (hf : Peak b F) :
    ∃ (a : ℤ) (u : Fin 5 → ℤ), (∀ i ∈ F, a + ∑ j, u j * b j i = 0) ∧
      (∀ i, i ∉ F → a + ∑ j, u j * b j i ≠ 0) := by
  have rep (i : Fin n) : Represents b {i} (fun j => b j i) := by
    refine ⟨fun j => if j = i then 1 else 0,?_,?_,?_,?_⟩
    · intro j; by_cases h : j = i <;> simp [h]
    · intro j; by_cases h : j = i <;> simp [h]
    · simp
    · intro j; simp
  simpa only [singleton_subset_iff] using pair_expose_family hf rep

assert_kernel_only pair_expose_family
assert_kernel_only pair_expose
#print axioms Zakharov.Lattice.pair_expose
end Zakharov.Lattice
