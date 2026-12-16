import TetraStereo.Combinatorics.UniversalFiberGeoTest
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # A field containing a square root

Each successive square root costs at most a factor two in the
dimension of a single common real number field. The dimension
bounds the degree of every element of that field.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber
open Polynomial
open scoped IntermediateField

theorem extend_square (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    {x : ℝ} (h : x^2 ∈ K) :
    ∃ E : IntermediateField ℚ ℝ, K ≤ E ∧ x ∈ E ∧ FiniteDimensional ℚ E ∧
      Module.finrank ℚ E ≤ Module.finrank ℚ K * 2 := by
  let a : K := ⟨x^2,h⟩
  have mon : Monic (X^2 - C a) := monic_X_pow_sub_C a (by decide)
  have root : aeval x (X^2 - C a) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hx : IsIntegral K x := ⟨_,mon,root⟩
  have d : (minpoly K x).natDegree ≤ 2 :=
    (natDegree_le_natDegree (minpoly.min K _ mon root)).trans_eq natDegree_X_pow_sub_C
  let E := K⟮x⟯
  haveI : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx
  refine ⟨E.restrictScalars ℚ,?_,IntermediateField.mem_adjoin_simple_self K x,
    FiniteDimensional.trans ℚ K E,?_⟩
  · intro y hy
    exact E.algebraMap_mem (⟨y,hy⟩ : K)
  · change Module.finrank ℚ E ≤ _
    rw [← Module.finrank_mul_finrank ℚ K E]
    exact Nat.mul_le_mul_left _ ((IntermediateField.adjoin.finrank hx).trans_le d)

theorem degree_of_mem (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    {x : ℝ} (h : x ∈ K) :
    IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ Module.finrank ℚ K := by
  let y : K := ⟨x,h⟩
  change IsIntegral ℚ (algebraMap K ℝ y) ∧ _
  refine ⟨(IsIntegral.of_finite ℚ y).map K.val,?_⟩
  have d := minpoly.natDegree_le (K := ℚ) y
  rw [← minpoly.algebraMap_eq (algebraMap K ℝ).injective] at d
  exact d

assert_kernel_only extend_square
assert_kernel_only degree_of_mem
end TetraStereo.Combinatorics.Universal.Patch.Fiber
