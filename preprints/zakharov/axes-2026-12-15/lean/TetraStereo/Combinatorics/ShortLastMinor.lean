import TetraStereo.Combinatorics.ShortDet
import TetraStereo.Combinatorics.ShortMinors

/-!
# Linear tests for a single free column

All other coordinate columns are integral. A prescribed test may have
larger entries than the fixed coordinates. Expanding just the free column
keeps the coefficient budget uniform even for deficient restrictions.
-/
namespace Zakharov.Last
open Matrix ShortDet
open scoped Classical

variable {K ι κ L : Type} [Field K] {k : ℕ}

/-- Only seven-term homogeneous relations need to survive. The labels
need not be distinct. -/
def same (x : L → K) (y : L → ℚ) : Prop :=
  ∀ k ≤ 7, ∀ f : Fin k → L, ∀ c : Fin k → ℤ, (∀ i, (c i).natAbs ≤ 2^7170) →
    ((∑ i, (c i : K) * x (f i)) = 0 ↔ (∑ i, (c i : ℚ) * y (f i)) = 0)

theorem same.pull {x : L → K} {y : L → ℚ} (h : same x y) (f : ι → L) :
    same (x ∘ f) (y ∘ f) :=
  fun k hk g => h k hk (f ∘ g)

/-- A single augmented column costs at most 1791 extra bits. -/
theorem cofactor_bound (hk : k ≤ 6) (A : Matrix (Fin k) (Fin k) ℤ)
    (hbig : ∀ i j, (A i j).natAbs ≤ 2^2685)
    (hsmall : ∀ j j', j ≠ j' →
      (∀ i, (A i j).natAbs ≤ 2^894) ∨ (∀ i, (A i j').natAbs ≤ 2^894)) :
    A.det.natAbs ≤ 2^7170 := by
  let B (j : Fin k) := if ∀ i, (A i j).natAbs ≤ 2^894 then 2^894 else (2:ℕ)^2685
  have b (j i : Fin k) : (Aᵀ j i).natAbs ≤ B j := by
    by_cases h : ∀ i, (A i j).natAbs ≤ 2^894
    · exact (h i).trans (le_of_eq (if_pos h).symm)
    · exact (hbig i j).trans (le_of_eq (if_neg h).symm)
  have prod : (∏ j, B j) ≤ (2^894)^k * 2^1791 := by
    by_cases h : ∀ j, ∀ i, (A i j).natAbs ≤ 2^894
    · simp only [B,if_pos (h _),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    push Not at h
    obtain ⟨j,i,he⟩ := h
    have each : ∀ j' ∈ Finset.univ.erase j, B j' = 2^894 := by
      intro j' hj'
      have h := (hsmall j' j (Finset.mem_erase.mp hj').1).resolve_right
        (fun le => he.not_ge (le i))
      exact if_pos h
    rw [← Finset.prod_erase_mul Finset.univ B (Finset.mem_univ j),
      Finset.prod_congr rfl each,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ,Fintype.card_fin]
    have hb : B j = 2^894 * 2^1791 := by
      unfold B
      rw [if_neg (fun le => he.not_ge (le i)),← pow_add]
    rw [hb,← mul_assoc,← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt (Fin.pos j))]
  have hd := ShortMinors.minor_bound Aᵀ B b id
  rw [submatrix_id_id,det_transpose,Fintype.card_fin] at hd
  exact hd.trans <| (Nat.mul_le_mul (Nat.factorial_le hk)
    (prod.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide +kernel : 1 ≤ (2:ℕ)^894) hk)))).trans
      (by decide +kernel)

noncomputable def fill (A : Matrix ι κ ℤ) (v : κ) (x : ι → K) : Matrix ι κ K :=
  Matrix.of fun i j => if j = v then x i else (A i j : K)

theorem minor_form (A : Matrix ι κ ℤ) (v : κ)
    (f : Fin (k+1) → ι) (g : Fin (k+1) → κ) (hg : Function.Injective g)
    (j : Fin (k+1)) (hj : g j = v) (x : ι → K) :
    ((fill A v x).submatrix f g).det =
      ∑ i, (((-1 : ℤ)^(i.val+j.val) *
        (A.submatrix (f ∘ i.succAbove) (g ∘ j.succAbove)).det : ℤ) : K) * x (f i) := by
  rw [det_succ_column _ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (((fill A v x).submatrix f g).submatrix i.succAbove j.succAbove) =
      (A.submatrix (f ∘ i.succAbove) (g ∘ j.succAbove)).map (Int.castRingHom K) := by
    ext l u
    have hn : g (j.succAbove u) ≠ v := hj ▸ hg.ne (Fin.succAbove_ne j u)
    simp [fill,hn]
  have hdet : ((A.submatrix (f ∘ i.succAbove) (g ∘ j.succAbove)).det : K) =
      ((A.submatrix (f ∘ i.succAbove) (g ∘ j.succAbove)).map (Int.castRingHom K)).det :=
    (Int.castRingHom K).map_det _
  rw [h, ← hdet, submatrix_apply,hj,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  simp only [fill,of_apply,if_true]
  ring

assert_kernel_only cofactor_bound
assert_kernel_only minor_form
end Zakharov.Last
