import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A binary family with fixed proper marginals

Only the third-order parity moment depends on the parameter. A rational
change of basis on the last coordinate fixes the constant vector and
rescales the alternating vector. Its entries may be negative.
-/

namespace Gaussian.Binary

abbrev Bit := Fin 2

def v (i : Bit) : ℚ := if i = 0 then 1 else -1

private theorem v_zero : v 0 = 1 := rfl
private theorem v_one : v 1 = -1 := rfl

def T (t : ℚ) (i j k : Bit) : ℚ := (1 + t * v i * v j * v k) / 8

theorem positive {t : ℚ} (ht : 0 < t) (ht' : t < 1) (i j k : Bit) :
    0 < T t i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [T, v] <;> linarith

theorem pair₁₂ (t : ℚ) (i j : Bit) : ∑ k, T t i j k = 1/4 := by
  simp [Fin.sum_univ_two, T, v_zero, v_one]
  ring

theorem pair₁₃ (t : ℚ) (i k : Bit) : ∑ j, T t i j k = 1/4 := by
  simp [Fin.sum_univ_two, T, v_zero, v_one]
  ring

theorem pair₂₃ (t : ℚ) (j k : Bit) : ∑ i, T t i j k = 1/4 := by
  simp [Fin.sum_univ_two, T, v_zero, v_one]
  ring

theorem single₁ (t : ℚ) (i : Bit) : ∑ j, ∑ k, T t i j k = 1/2 := by
  simp only [pair₁₂]
  norm_num [Fin.sum_univ_two]

theorem single₂ (t : ℚ) (j : Bit) : ∑ i, ∑ k, T t i j k = 1/2 := by
  simp only [pair₁₂]
  norm_num [Fin.sum_univ_two]

theorem single₃ (t : ℚ) (k : Bit) : ∑ i, ∑ j, T t i j k = 1/2 := by
  simp only [pair₁₃]
  norm_num [Fin.sum_univ_two]

theorem total (t : ℚ) : ∑ i, ∑ j, ∑ k, T t i j k = 1 := by
  simp only [single₁]
  norm_num [Fin.sum_univ_two]

theorem parity (t : ℚ) :
    ∑ i, ∑ j, ∑ k, T t i j k * v i * v j * v k = t := by
  simp [Fin.sum_univ_two, T, v_zero, v_one]
  ring

theorem injective : Function.Injective T := by
  intro s t h
  rw [← parity s, h, parity]

/-- Diagonal in the constant and alternating basis, with eigenvalues 1 and r. -/
def M (r : ℚ) : Matrix Bit Bit ℚ :=
  Matrix.of fun i j => (1 + r * v i * v j) / 2

theorem column_sum (r : ℚ) (j : Bit) : ∑ i, M r i j = 1 := by
  simp [Fin.sum_univ_two, M, v_zero, v_one]
  ring

theorem fixes_one (r : ℚ) : (M r).mulVec (fun _ => 1) = fun _ => 1 := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, v_zero, v_one]
  ring

theorem scales_v (r : ℚ) : (M r).mulVec v = fun i => r * v i := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, v_zero, v_one]
  ring

theorem preserves_sum (r : ℚ) (x : Bit → ℚ) : ∑ i, (M r).mulVec x i = ∑ i, x i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, column_sum, one_mul]

theorem composition (a b : ℚ) : M a * M b = M (a * b) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, M, v_zero, v_one]
  ring

theorem identity : M 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M, v, Matrix.one_apply]

theorem action (r s : ℚ) (i j : Bit) : (M r).mulVec (T s i j) = T (r * s) i j := by
  funext k
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, T, v_zero, v_one]
  ring

/-- The explicit transport and its inverse each preserve the sum of every fibre. -/
theorem equivalence {s t : ℚ} (hs : s ≠ 0) (ht : t ≠ 0) :
    M (t/s) * M (s/t) = 1 ∧ M (s/t) * M (t/s) = 1 ∧
    (∀ x, ∑ i, (M (t/s)).mulVec x i = ∑ i, x i) ∧
    (∀ x, ∑ i, (M (s/t)).mulVec x i = ∑ i, x i) ∧
    (∀ i j, (M (t/s)).mulVec (T s i j) = T t i j) ∧
    (∀ i j, (M (s/t)).mulVec (T t i j) = T s i j) := by
  refine ⟨?_, ?_, preserves_sum _, preserves_sum _, ?_, ?_⟩
  · rw [composition, div_mul_div_cancel₀ hs, div_self ht, identity]
  · rw [composition, div_mul_div_cancel₀ ht, div_self hs, identity]
  · intro i j
    rw [action, div_mul_cancel₀ _ hs]
  · intro i j
    rw [action, div_mul_cancel₀ _ ht]

#print axioms positive
#print axioms pair₁₂
#print axioms pair₁₃
#print axioms pair₂₃
#print axioms single₁
#print axioms single₂
#print axioms single₃
#print axioms total
#print axioms parity
#print axioms injective
#print axioms column_sum
#print axioms fixes_one
#print axioms scales_v
#print axioms equivalence

end Gaussian.Binary
