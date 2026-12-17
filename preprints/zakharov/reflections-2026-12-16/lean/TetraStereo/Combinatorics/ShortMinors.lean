import TetraStereo.KernelOnly
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Maximal minors of bounded integer rows

For a rectangular integer matrix with a bound for each row, rational independence
is preserved at every prime exceeding the product bound for a maximal minor.
An arbitrary integer row in the rational span is then in the reduced span.
No bound on this extra row is needed.
-/

namespace Zakharov.ShortMinors

open Matrix
variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- The Leibniz bound uses the separate radius of each row. -/
theorem minor_bound (A : Matrix I J ℤ) (B : I → ℕ)
    (hb : ∀ i j, (A i j).natAbs ≤ B i) (c : I → J) :
    (A.submatrix id c).det.natAbs ≤ (Fintype.card I).factorial * ∏ i, B i := by
  let v : AbsoluteValue ℤ ℤ := AbsoluteValue.abs
  let D := A.submatrix id c
  have h : v D.det ≤ ((Fintype.card I).factorial : ℤ) * ∏ i, (B i : ℤ) := by
    rw [Matrix.det_apply]
    refine (v.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm I, ∏ i, (B i : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [v.map_units_int_smul, v.map_prod, ← Equiv.prod_comp σ (fun i => (B i : ℤ))]
        refine Finset.prod_le_prod (fun _ _ => v.nonneg _) ?_
        intro i _
        change |A (σ i) (c i)| ≤ (B (σ i) : ℤ)
        rw [Int.abs_eq_natAbs]
        exact Int.ofNat_le.mpr (hb _ _)
      _ = _ := by simp [Fintype.card_perm]
  change |D.det| ≤ _ at h
  rw [Int.abs_eq_natAbs, ← Nat.cast_prod, ← Nat.cast_mul] at h
  exact Int.ofNat_le.mp h

/-- With a constant first row, the zero-based index `t` denotes `t+1` rows.
This identifies the product bound with the recursive minor estimate. -/
theorem initial_product (B E : ℕ → ℕ) (h0 : E 0 = 1)
    (hs : ∀ t, E (t+1) = (t+2) * E t * B t) (t : ℕ) :
    (Fintype.card (Fin (t+1))).factorial *
      (∏ i : Fin (t+1), Fin.cons (1 : ℕ) (fun j : Fin t => B j.val) i) = E t := by
  simp only [Fintype.card_fin, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    rw [hs t, ← ih, Nat.factorial_succ, Fin.prod_univ_castSucc]
    simp [Nat.mul_assoc]

/-- The special case of the recursive estimate starting with the constant row. -/
theorem initial_bound (B E : ℕ → ℕ) (h0 : E 0 = 1)
    (hs : ∀ t, E (t+1) = (t+2) * E t * B t) {t : ℕ}
    (A : Matrix (Fin (t+1)) J ℤ) (hc : ∀ j, A 0 j = 1)
    (hb : ∀ i : Fin t, ∀ j, (A i.succ j).natAbs ≤ B i.val) (c : Fin (t+1) → J) :
    (A.submatrix id c).det.natAbs ≤ E t := by
  refine (minor_bound A _ ?_ c).trans (initial_product B E h0 hs t).le
  intro i j
  cases i using Fin.cases with
  | zero => simp [hc]
  | succ i => simpa using hb i j

variable [Fintype J]

/-- Choose a full-rank square submatrix by selecting a basis among the columns. -/
theorem exists_minor {K : Type*} [Field K] (A : Matrix I J K)
    (hA : LinearIndependent K A.row) :
    ∃ c : I → J, Function.Injective c ∧ (A.submatrix id c).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K A.col
  letI : Fintype κ := Fintype.ofInjective a ha
  have heq : Fintype.card I = Fintype.card κ := by
    rw [← hA.rank_matrix, A.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
  let e := Fintype.equivOfCardEq heq
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact hli.comp e e.injective

omit [Fintype J] in
theorem independent_of_minor {K : Type*} [Field K] (A : Matrix I J K)
    (c : I → J) (hc : (A.submatrix id c).det ≠ 0) : LinearIndependent K A.row :=
  LinearIndependent.of_comp (LinearMap.funLeft K K c)
    (Matrix.linearIndependent_rows_of_det_ne_zero hc)

omit [Fintype J] in
private theorem cast_det {K : Type*} [Field K] (A : Matrix I J ℤ) (c : I → J) :
    ((A.submatrix id c).det : K) =
      ((A.map (Int.castRingHom K)).submatrix id c).det :=
  (Int.castRingHom K).map_det _

variable {p : ℕ} [Fact p.Prime]

/-- Independent rows modulo a prime are always independent in characteristic zero. -/
theorem independent_of_mod (A : Matrix I J ℤ)
    (hA : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row) :
    LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row := by
  obtain ⟨c, _, hc⟩ := exists_minor _ hA
  apply independent_of_minor _ c
  rw [← cast_det]
  rw [← cast_det] at hc
  exact fun h => hc (by rw [Int.cast_eq_zero.mp h, Int.cast_zero])

/-- Bounded independent rows retain full rank under reduction. -/
theorem independent_mod (A : Matrix I J ℤ) (B : I → ℕ)
    (hb : ∀ i j, (A i j).natAbs ≤ B i)
    (hA : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row)
    (hp : (Fintype.card I).factorial * (∏ i, B i) < p) :
    LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row := by
  obtain ⟨c, _, hc⟩ := exists_minor _ hA
  apply independent_of_minor _ c
  rw [← cast_det]
  rw [← cast_det] at hc
  intro he
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp he)
    (by simpa using (minor_bound A B hb c).trans_lt hp)
  exact hc (by rw [hzero, Int.cast_zero])

/-- Reduce a row from the saturated integer row lattice, without bounding its size. -/
theorem saturated_mod (A : Matrix I J ℤ) (B : I → ℕ)
    (hb : ∀ i j, (A i j).natAbs ≤ B i)
    (hA : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row)
    (hp : (Fintype.card I).factorial * (∏ i, B i) < p)
    (r : J → ℤ)
    (hr : (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row)) :
    (fun j => (r j : ZMod p)) ∈ Submodule.span (ZMod p)
      (Set.range (A.map (Int.castRingHom (ZMod p))).row) := by
  by_contra hn
  let M : Matrix (Option I) J ℤ := Matrix.of (fun i => Option.casesOn' i r A.row)
  have hM : LinearIndependent (ZMod p) (M.map (Int.castRingHom (ZMod p))).row := by
    apply linearIndependent_option.mpr
    exact ⟨independent_mod A B hb hA hp, hn⟩
  exact (linearIndependent_option.mp (independent_of_mod M hM)).2 hr

assert_kernel_only minor_bound
assert_kernel_only initial_bound
assert_kernel_only independent_mod
assert_kernel_only saturated_mod
#print axioms Zakharov.ShortMinors.minor_bound
#print axioms Zakharov.ShortMinors.independent_mod
#print axioms Zakharov.ShortMinors.saturated_mod

end Zakharov.ShortMinors
