import TetraStereo.Combinatorics.ShortLastMinor

/-!
# Replacing a free coordinate in every local rank test

The homogeneous and augmented point matrices are treated simultaneously.
The zero pattern of their minors is preserved on every restriction.
-/

namespace Zakharov.Last
open Matrix Short ShortDet
open scoped Classical

variable {ι κ : Type} {d k : ℕ} {K : Type} [Field K] {x : ι → K} {y : ι → ℚ}

def faithful (K : Type) [Field K] : Prop :=
  ∀ a : ℤ, a.natAbs ≤ 2^20000 → ((a : K) = 0 ↔ a = 0)

theorem same.det (hs : same x y) (hK : faithful K) (A : Matrix ι κ ℤ) (v b : κ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2^2685)
    (hB : ∀ i j, j ≠ b → (A i j).natAbs ≤ 2^894)
    (hk : k ≤ 7) (f : Fin k → ι) (g : Fin k → κ) (hg : Function.Injective g) :
    ((fill A v x).submatrix f g).det = 0 ↔ ((fill A v y).submatrix f g).det = 0 := by
  by_cases h : ∃ j, g j = v
  · obtain ⟨j,hj⟩ := h
    cases k with
    | zero => exact Fin.elim0 j
    | succ k =>
      rw [minor_form A v f g hg j hj,minor_form A v f g hg j hj]
      apply hs _ hk f
      intro i
      simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
      apply cofactor_bound (by omega)
      · exact fun _ _ => hA _ _
      · intro l l' ne
        by_cases hb : g (j.succAbove l) = b
        · have hn : g (j.succAbove l') ≠ b := by
            rw [← hb]
            exact hg.ne (fun he => ne.symm (Fin.succAbove_right_inj.mp he))
          exact Or.inr (fun _ => hB _ _ hn)
        · exact Or.inl (fun _ => hB _ _ hb)
  · push Not at h
    have he (E : Type) [Field E] (z : ι → E) :
        ((fill A v z).submatrix f g).det = ((A.submatrix f g).det : E) := by
      have hm : (fill A v z).submatrix f g = (A.submatrix f g).map (Int.castRingHom E) := by
        ext i j
        simp [fill,h j]
      rw [hm]
      exact ((Int.castRingHom E).map_det _).symm
    have hb := ShortMinors.minor_bound (A.submatrix f g) (fun _ => 2^2685)
      (fun _ _ => hA _ _) id
    rw [submatrix_id_id,Fintype.card_fin,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
    have hm : (A.submatrix f g).det.natAbs ≤ 2^20000 := by
      refine hb.trans ((Nat.mul_le_mul (Nat.factorial_le hk)
        (Nat.pow_le_pow_right (by decide +kernel : 1 ≤ (2:ℕ)^2685) hk)).trans ?_)
      decide +kernel
    rw [he,he,hK _ hm,Int.cast_eq_zero]

theorem same.minor (hs : same x y) (hK : faithful K) (A : Matrix ι κ ℤ) (v b : κ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2^2685)
    (hB : ∀ i j, j ≠ b → (A i j).natAbs ≤ 2^894)
    (hk : k ≤ 7) : hasMinor (fill A v x) k ↔ hasMinor (fill A v y) k := by
  refine exists_congr fun f => and_congr_right fun _ => exists_congr fun g =>
    and_congr_right fun hg => not_congr (hs.det hK A v b hA hB hk f g hg)

/-- Coordinate zero is the single free coordinate. -/
def point (P : ι → Fin d → ℤ) (x : ι → K) (i : ι) : Fin (d+1) → K :=
  Fin.cons (x i) (fun j => (P i j : K))

private def fixed (P : ι → Fin d → ℤ) : Matrix ι (Option (Fin (d+1))) ℤ :=
  Matrix.of fun i j => j.elim 1 (Fin.cons 0 (P i))

private theorem as_base (P : ι → Fin d → ℤ) (x : ι → K) :
    base (point P x) = fill (fixed P) (some 0) x := by
  ext i j
  cases j with
  | none => simp [base,fill,fixed]
  | some j =>
    cases j using Fin.cases with
    | zero => simp [base,fill,point]
    | succ j => simp [base,fill,point,fixed]

private def extra (P : ι → Fin d → ℤ) (r : ι → ℤ) :
    Matrix ι (Option (Option (Fin (d+1)))) ℤ :=
  Matrix.of fun i j => j.elim (r i) ((fixed P).row i)

private theorem as_aug (P : ι → Fin d → ℤ) (x : ι → K) (r : ι → ℤ) :
    aug (point P x) r = fill (extra P r) (some (some 0)) x := by
  ext i j
  cases j with
  | none => simp [aug,fill,extra]
  | some j =>
    change base (point P x) i j = _
    rw [as_base]
    simp [fill,extra,Matrix.row]

private theorem fixed_small (P : ι → Fin d → ℤ)
    (hP : ∀ i j, (P i j).natAbs ≤ 2^894) (i : ι) (j : Option (Fin (d+1))) :
    (fixed P i j).natAbs ≤ 2^894 := by
  cases j with
  | none => exact (by decide +kernel : (1 : ℤ).natAbs ≤ 2^894)
  | some j =>
    cases j using Fin.cases with
    | zero => exact (by decide +kernel : (0 : ℤ).natAbs ≤ 2^894)
    | succ j => exact hP i j

theorem same.affine_iff [Fintype ι] (hs : same x y) (hK : faithful K) (P : ι → Fin d → ℤ)
    (hd : d ≤ 4) (hP : ∀ i j, (P i j).natAbs ≤ 2^894) (r : ι → ℤ)
    (hr : ∀ i, (r i).natAbs ≤ 2^2685) :
    affine (point P x) r ↔ affine (point P y) r := by
  have hb := fixed_small P hP
  have hm (i j) := (hb i j).trans (by decide +kernel : (2:ℕ)^894 ≤ 2^2685)
  have ha : ∀ i j, (extra P r i j).natAbs ≤ 2^2685 := by
    rintro i (_|j)
    · exact hr i
    · exact hm i j
  have hsmall : ∀ i j, j ≠ none → (extra P r i j).natAbs ≤ 2^894 := by
    rintro i (_|j) ne
    · exact (ne rfl).elim
    · exact hb i j
  rw [affine_iff_minor,affine_iff_minor,as_base,as_base,as_aug,as_aug]
  refine exists_congr fun j => and_congr_right fun hj => and_congr
    (hs.minor hK _ _ none hm (fun i l _ => hb i l) (by omega))
    (not_congr (hs.minor hK _ _ none ha hsmall (by omega)))

assert_kernel_only same.det
assert_kernel_only same.minor
assert_kernel_only same.affine_iff
end Zakharov.Last
