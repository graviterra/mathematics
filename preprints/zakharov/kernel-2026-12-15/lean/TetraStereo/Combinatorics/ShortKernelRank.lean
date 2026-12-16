import TetraStereo.Combinatorics.ShortLastTransfer

/-!
# Uniform rank and linear solvability at the prime cutoff

The number of unknowns bounds all minor sizes. There is no bound on
the number of equations. The extra column in the rank bound is reserved
for the right-hand side of an inhomogeneous system.
-/

namespace Zakharov.Last
open Matrix ShortDet

variable {I J : Type} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]

private theorem pivot_cost {k : ℕ} (hk : k ≤ 127) :
    k.factorial * (2^2685)^k ≤ 2^1048576 := by
  have hf : k.factorial ≤ (2^7)^k :=
    (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (hk.trans (by decide)) _)
  apply (Nat.mul_le_mul_right _ hf).trans
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact power (by omega)

omit [Fintype I] in
/-- A square minor has the same vanishing pattern in both fields.
Only the injectivity of the column selection enters the size estimate. -/
private theorem pivot_zero (hp : 2^1048576 < p) (A : Matrix I J ℤ)
    (hc : Fintype.card J ≤ 127) (hb : ∀ i j, (A i j).natAbs ≤ 2^2685)
    {k : ℕ} (f : Fin k → I) (g : Fin k → J) (hg : Function.Injective g) :
    ((A.map (Int.castRingHom (ZMod p))).submatrix f g).det = 0 ↔
      ((A.map (Int.castRingHom ℚ)).submatrix f g).det = 0 := by
  have hk : k ≤ 127 := by simpa using (Fintype.card_le_of_injective g hg).trans hc
  have bound := ShortMinors.minor_bound (A.submatrix f g) (fun _ => 2^2685)
    (fun _ _ => hb _ _) id
  rw [submatrix_id_id, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at bound
  have hdet (K : Type) [Field K] :
      ((A.map (Int.castRingHom K)).submatrix f g).det = ((A.submatrix f g).det : K) :=
    ((Int.castRingHom K).map_det _).symm
  rw [hdet, hdet, Int.cast_eq_zero (α := ℚ)]
  refine ⟨fun h => ?_, fun h => h ▸ Int.cast_zero⟩
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp h)
    (by simpa using (bound.trans (pivot_cost hk)).trans_lt hp)

theorem rank_iff (hp : 2^1048576 < p) (A : Matrix I J ℤ)
    (hc : Fintype.card J ≤ 127) (hb : ∀ i j, (A i j).natAbs ≤ 2^2685) :
    (A.map (Int.castRingHom (ZMod p))).rank = (A.map (Int.castRingHom ℚ)).rank := by
  have eq (k : ℕ) : k ≤ (A.map (Int.castRingHom (ZMod p))).rank ↔
      k ≤ (A.map (Int.castRingHom ℚ)).rank := by
    rw [← minor_iff, ← minor_iff]
    exact exists_congr fun f => and_congr_right fun _ => exists_congr fun g =>
      and_congr_right fun hg => not_congr (pivot_zero hp A hc hb f g hg)
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

private def extend (A : Matrix I J ℤ) (v : I → ℤ) : Matrix I (Option J) ℤ :=
  Matrix.of fun i j => j.elim (v i) (A i)

private theorem solve_rank (K : Type) [Field K] (A : Matrix I J ℤ) (v : I → ℤ) :
    (∃ x : J → K, ∀ i, ∑ j, (A i j : K) * x j = v i) ↔
      ((extend A v).map (Int.castRingHom K)).rank ≤ (A.map (Int.castRingHom K)).rank := by
  let B := A.map (Int.castRingHom K)
  let C := (extend A v).map (Int.castRingHom K)
  have span : (∃ x : J → K, ∀ i, ∑ j, (A i j : K) * x j = v i) ↔
      (fun i => (v i : K)) ∈ Submodule.span K (Set.range B.col) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun x => ⟨fun h => funext fun i => ?_, fun h i => ?_⟩
    · simpa [Finset.sum_apply, B, Matrix.col, mul_comm] using h i
    · simpa [Finset.sum_apply, B, Matrix.col, mul_comm] using congrFun h i
  have le : Submodule.span K (Set.range B.col) ≤ Submodule.span K (Set.range C.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨some j,rfl⟩
  rw [span, C.rank_eq_finrank_span_cols, B.rank_eq_finrank_span_cols]
  constructor
  · intro h
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨(_|j),rfl⟩
    · exact h
    · exact Submodule.subset_span ⟨j,rfl⟩
  · intro h
    rw [Submodule.eq_of_le_of_finrank_le le h]
    exact Submodule.subset_span ⟨none,rfl⟩

theorem system_iff (hp : 2^1048576 < p) (A : Matrix I J ℤ)
    (hc : Fintype.card J ≤ 126) (hb : ∀ i j, (A i j).natAbs ≤ 2^2685)
    (v : I → ℤ) (hv : ∀ i, (v i).natAbs ≤ 2^2685) :
    (∃ x : J → ZMod p, ∀ i, ∑ j, (A i j : ZMod p) * x j = v i) ↔
      (∃ x : J → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j = v i) := by
  have c : Fintype.card (Option J) ≤ 127 := by rw [Fintype.card_option]; omega
  have b : ∀ i j, (extend A v i j).natAbs ≤ 2^2685 := by
    rintro i (_|j)
    · exact hv i
    · exact hb i j
  rw [solve_rank, solve_rank, rank_iff hp (extend A v) c b, rank_iff hp A (by omega) hb]

assert_kernel_only rank_iff
assert_kernel_only system_iff
#print axioms Zakharov.Last.system_iff

end Zakharov.Last
