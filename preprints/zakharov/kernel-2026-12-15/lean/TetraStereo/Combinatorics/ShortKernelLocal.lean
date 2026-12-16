import TetraStereo.Combinatorics.SmallLinear

/-!
# Short integral equations for membership in a local four-row space

Choose four columns independent at the prime in question. Cramer's rule
expresses every other column using that same pivot. Clearing its determinant
gives one integral equation per label, supported on at most five labels.
-/

namespace Zakharov.Last
open Matrix Finset
open scoped Classical
set_option exponentiation.threshold 1200

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

private theorem det_four (B : Matrix (Fin 4) (Fin 4) ℤ)
    (hb : ∀ k l, (B k l).natAbs ≤ 2^297) : B.det.natAbs ≤ 2^1200 := by
  have h := ShortMinors.minor_bound B (fun _ => 2^297) hb id
  rw [submatrix_id_id, Fintype.card_fin, prod_const, card_univ, Fintype.card_fin] at h
  exact h.trans (by decide +kernel)

private theorem diff_four (a : ℤ) (b : Fin 4 → ℤ) (ha : a.natAbs ≤ 2^1200)
    (hb : ∀ k, (b k).natAbs ≤ 2^1200) :
    (a - ∑ k, b k).natAbs ≤ 2^2685 := by
  have h (s : Finset (Fin 4)) : (∑ k ∈ s, b k).natAbs ≤ s.card * 2^1200 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi, add_mul, one_mul, add_comm (s.card * _)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hb i) ih)
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg]
  exact (Nat.add_le_add ha (h univ)).trans (by rw [card_univ,Fintype.card_fin]; decide +kernel)

private noncomputable def localSystem (A : Matrix (Fin 4) ι ℤ) (c : Fin 4 → ι) :
    Matrix ι ι ℤ :=
  let B := A.submatrix id c
  Matrix.of fun i j => (if i = j then B.det else 0) -
    ∑ k, if c k = j then B.cramer (A.col i) k else 0

omit [Fintype ι] in
private theorem system_bound (A : Matrix (Fin 4) ι ℤ) (c : Fin 4 → ι)
    (hb : ∀ k i, (A k i).natAbs ≤ 2^297) (i j : ι) :
    (localSystem A c i j).natAbs ≤ 2^2685 := by
  change ((if i = j then (A.submatrix id c).det else 0) -
    ∑ k, if c k = j then (A.submatrix id c).cramer (A.col i) k else 0).natAbs ≤ _
  apply diff_four
  · split
    · exact det_four _ (fun _ _ => hb _ _)
    · simp
  · intro k
    split
    · rw [cramer_apply]
      apply det_four
      intro a b
      rw [updateCol_apply]
      split <;> exact hb _ _
    · simp

private theorem system_eval (A : Matrix (Fin 4) ι ℤ) (c : Fin 4 → ι)
    (i : ι) (v : ι → ZMod p) :
    ∑ j, (localSystem A c i j : ZMod p) * v j =
      ((A.submatrix id c).det : ZMod p) * v i -
        ∑ k, ((A.submatrix id c).cramer (A.col i) k : ZMod p) * v (c k) := by
  simp only [localSystem, of_apply, Int.cast_sub, Int.cast_sum, sub_mul,
    sum_sub_distrib, sum_mul]
  congr 1
  · simp [ite_mul]
  · rw [sum_comm]
    simp [ite_mul]

theorem local_rows (A : Matrix (Fin 4) ι ℤ) (hb : ∀ i j, (A i j).natAbs ≤ 2^297)
    (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row) :
    ∃ D : Matrix ι ι ℤ, (∀ i j, (D i j).natAbs ≤ 2^2685) ∧
      ∀ v : ι → ZMod p, (∀ i, ∑ j, (D i j : ZMod p) * v j = 0) ↔
        v ∈ Submodule.span (ZMod p) (Set.range (A.map (Int.castRingHom (ZMod p))).row) := by
  obtain ⟨c,_,hc⟩ := ShortMinors.exists_minor _ hi
  let B := A.submatrix id c
  let R := A.map (Int.castRingHom (ZMod p))
  let S := Submodule.span (ZMod p) (Set.range R.row)
  have hd : (B.det : ZMod p) ≠ 0 := by
    have he : (B.det : ZMod p) = (R.submatrix id c).det := (Int.castRingHom (ZMod p)).map_det _
    exact he.symm ▸ hc
  refine ⟨localSystem A c, system_bound A c hb, fun v => ⟨fun hv => ?_, fun hv i => ?_⟩⟩
  · let C (k : Fin 4) (i : ι) := (B.cramer (A.col i) k : ZMod p)
    have mem (k : Fin 4) : C k ∈ S := by
      apply (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mpr
      refine ⟨fun l => (B.adjugate k l : ZMod p), ?_⟩
      funext i
      simp [C, cramer_eq_adjugate_mulVec, mulVec, dotProduct, Finset.sum_apply, R, Matrix.row, Matrix.col]
    have eq : (B.det : ZMod p) • v = ∑ k, v (c k) • C k := by
      funext i
      have e := hv i
      rw [system_eval,sub_eq_zero] at e
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, C, B, mul_comm] using e
    have mem' : (B.det : ZMod p) • v ∈ S :=
      eq.symm ▸ S.sum_mem (fun k _ => S.smul_mem _ (mem k))
    simpa only [inv_smul_smul₀ hd] using S.smul_mem (B.det : ZMod p)⁻¹ mem'
  · let w := fun j => (localSystem A c i j : ZMod p)
    have orth (k : Fin 4) : R.row k ⬝ᵥ w = 0 := by
      rw [dotProduct_comm]
      change ∑ j, (localSystem A c i j : ZMod p) * R.row k j = 0
      rw [system_eval,sub_eq_zero]
      have he : ∑ l, B k l * B.cramer (A.col i) l = B.det * A k i :=
        congrFun (mulVec_cramer B (A.col i)) k
      simpa only [Int.cast_sum, Int.cast_mul, R, B, Matrix.row, map_apply,
        Int.coe_castRingHom, submatrix_apply, id_eq, mul_comm] using
        congrArg (Int.cast (R := ZMod p)) he.symm
    exact (dotProduct_comm w v).trans (SmallLinear.orthogonal w orth hv)

assert_kernel_only local_rows
#print axioms Zakharov.Last.local_rows
end Zakharov.Last
