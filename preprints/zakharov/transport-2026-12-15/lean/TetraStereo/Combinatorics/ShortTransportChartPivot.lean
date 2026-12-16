import TetraStereo.Combinatorics.ShortTransportChart

/-!
# Normalizing independent rows at a set of pivot labels

A change of basis preserves all simultaneous zero sums, in both
directions, as well as every already vanishing column.
-/
namespace Zakharov.Transport
open Finset

variable {K I : Type} [Field K] [Fintype I] {n m : ℕ}

private theorem matrix_zero (M : Matrix I I K) (A : Matrix I (Fin n) K)
    (g : Fin m → Fin n) (h : ∀ i, ∑ q, A i (g q) = 0) :
    ∀ i, ∑ q, (M * A) i (g q) = 0 := by
  intro i
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp [← mul_sum,h]

theorem pivots [DecidableEq I] (m : ℕ) (T : I → Fin n → K)
    (hi : LinearIndependent K T) :
    ∃ c : I → Fin n, Function.Injective c ∧ ∃ U : I → Fin n → K,
      (∀ i j, U i (c j) = if i = j then 1 else 0) ∧
      (∀ i t, (∀ l, T l t = 0) → U i t = 0) ∧
      ∀ g : Fin m → Fin n, (∀ i, ∑ q, U i (g q) = 0) ↔ ∀ i, ∑ q, T i (g q) = 0 := by
  let A : Matrix I (Fin n) K := Matrix.of T
  obtain ⟨c,hc,det⟩ := ShortMinors.exists_minor A hi
  let M := A.submatrix id c
  have su : IsUnit M.det := isUnit_iff_ne_zero.mpr det
  refine ⟨c,hc,(M⁻¹ * A).row,?_,?_,?_⟩
  · intro i j
    change (M⁻¹ * M) i j = _
    rw [Matrix.nonsing_inv_mul M su,Matrix.one_apply]
  · intro i t h
    change (M⁻¹ * A) i t = _
    simp [Matrix.mul_apply,A,h]
  · intro g
    refine ⟨fun h => ?_,matrix_zero M⁻¹ A g⟩
    have e := matrix_zero M (M⁻¹ * A) g h
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv M su,Matrix.one_mul] at e
    exact e

/-- Normalize the independent portion of any three residual rows and
set the remaining rows to zero. The type of active indices may be empty. -/
theorem residual (m : ℕ) (T : Fin 3 → Fin n → K) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : I → Fin 3),
      Function.Injective a ∧ ∃ c : I → Fin n, Function.Injective c ∧
      ∃ U : I → Fin n → K,
        (∀ i j, U i (c j) = if i = j then 1 else 0) ∧
        (∀ i t, (∀ l, T l t = 0) → U i t = 0) ∧
        ∀ g : Fin m → Fin n, (∀ i, ∑ q, U i (g q) = 0) → ∀ i, ∑ q, T i (g q) = 0 := by
  classical
  obtain ⟨I,a,ha,span,hi⟩ := exists_linearIndependent' K T
  letI : Fintype I := Fintype.ofInjective a ha
  obtain ⟨c,hc,U,unit,zero,keep⟩ := pivots m (T ∘ a) hi
  refine ⟨I,inferInstance,inferInstance,a,ha,c,hc,U,unit,fun i t h => zero i t (fun j => h (a j)),?_⟩
  intro g h i
  have hm : T i ∈ Submodule.span K (Set.range (T ∘ a)) := by
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  rw [← hv]
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum,(keep g).mp h,mul_zero,sum_const_zero]

assert_kernel_only pivots
assert_kernel_only residual
end Zakharov.Transport
