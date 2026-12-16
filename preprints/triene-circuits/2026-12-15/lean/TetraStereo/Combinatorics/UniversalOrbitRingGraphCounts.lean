import TetraStereo.Combinatorics.UniversalOrbitRingGraph

/-! # Exact composition of a nonempty chain, C(24n)H(40n+2) -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain

private theorem carbon_block :
    (∑ i : Fin 66, if i.val < 24 then 1 else 0 : ℕ) = 24 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 24 then 1 else 0)]
  decide +kernel

private theorem hydrogen_block :
    (∑ i : Fin 66, if 24 ≤ i.val ∧ i.val ≠ 30 ∧ i.val ≠ 41 then 1 else 0 : ℕ) = 40 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 24 ≤ i ∧ i ≠ 30 ∧ i ≠ 41 then 1 else 0)]
  decide +kernel

theorem carbon_count (n : ℕ) :
    (∑ a : Address n, if Present a ∧ a.2.val < 24 then 1 else 0 : ℕ) = 24*n := by
  have e (k : Fin n) (i : Fin 66) : (Present (k,i) ∧ i.val < 24) ↔ i.val < 24 :=
    ⟨And.right,fun h => ⟨present_safe (by omega),h⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [e,carbon_block]
  simp [Nat.mul_comm]

/-- Forty hydrogens per block and one end hydrogen at each terminus.
For a single block both end hydrogens belong to the same ring. -/
theorem hydrogen_count {n : ℕ} (hn : 0 < n) :
    (∑ a : Address n, if Present a ∧ 24 ≤ a.2.val then 1 else 0 : ℕ) = 40*n+2 := by
  let first : Fin n := ⟨0,hn⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have e (k : Fin n) (i : Fin 66) :
      (if Present (k,i) ∧ 24 ≤ i.val then 1 else 0 : ℕ) =
      (if 24 ≤ i.val ∧ i.val ≠ 30 ∧ i.val ≠ 41 then 1 else 0) +
      (if i = 30 then if k = last then 1 else 0 else 0) +
      (if i = 41 then if k = first then 1 else 0 else 0) := by
    simp only [Present,first,last,Fin.ext_iff]
    split_ifs <;> omega
  rw [Fintype.sum_prod_type]
  simp only [e,Finset.sum_add_distrib,hydrogen_block,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  simp [Nat.mul_comm,add_assoc]

assert_kernel_only carbon_count
assert_kernel_only hydrogen_count
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
