import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Rare swaps and the rounding estimate for prescribed row sizes.
The errors are measured as mass removed, not twice this mass. -/
namespace Graviterra.Sparse

/-- Interchanging the visible index and a hidden copy over a selector
makes a permutation supported there invisible to the new index. -/
theorem hidden {A B C : Type*} (E : B → Prop) [DecidablePred E]
    (g : A × B → A × B) (inside : ∀ x, E x.2 → E (g x).2)
    (outside : ∀ x, ¬ E x.2 → g x = x)
    (x : A × B) (a : A) (c : C) :
    (if E (g x).2 then (a,c) else ((g x).1,c)) =
      (if E x.2 then (a,c) else (x.1,c)) := by
  by_cases h : E x.2
  · simp [h, inside x h]
  · rw [outside x h]

theorem cost {X : Type*} (d : X → X → ℝ) (g : X → X)
    (sym : ∀ p q, d p q = d q p)
    (tri : ∀ p q r, d p r ≤ d p q + d q r)
    (iso : ∀ p q, d (g p) (g q) = d p q)
    {x y : X} (fixed : g y = y) : d x (g x) ≤ 2 * d x y := by
  have h := tri x y (g x)
  have h' := iso y x
  rw [fixed, sym y x] at h'
  linarith

/-- The directed loss l on a cell of mass p is at most p and at
most the mesh step r. For cutoff w use p/w to count heavy cells. -/
theorem loss {p l w r : ℝ} (hw : 0 < w) (lt : w < 1)
    (hp : 0 ≤ p) (pr : 0 ≤ r) (top : p ≤ 1)
    (first : l ≤ p) (mesh : l ≤ r) :
    l ≤ p * Real.log p / Real.log w + p * r / w := by
  have neg := Real.log_neg hw lt
  have low : 0 ≤ p * r / w := by positivity
  rcases hp.eq_or_lt with h|h
  · simp [← h] at first ⊢
    exact first
  rcases le_total p w with a|a
  · have est : p ≤ p * Real.log p / Real.log w := by
      rw [le_div_iff_of_neg neg]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log h a) hp
    linarith
  · have est : r ≤ p * r / w := by
      rw [le_div_iff₀ hw,mul_comm r]
      exact mul_le_mul_of_nonneg_right a pr
    have nn := div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp
      (Real.log_nonpos hp top)) neg.le
    linarith

end Graviterra.Sparse
#print axioms Graviterra.Sparse.hidden
#print axioms Graviterra.Sparse.cost
#print axioms Graviterra.Sparse.loss
