import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A distance test for joint dependence

The inputs are squared distances among the reports and to one further
point, the joint report scaled by `1/n`. The distance formulas are explicit
hypotheses. No origin or vector relations between placed points are required.
-/

namespace Gaussian.Centroid

variable {n : ℕ}

/-- The excess of half the ordered pair sum over the scaled radial sum
recovers the sum of the individual entropies minus the joint entropy. -/
theorem distance_gap (hn : 0 < n) (h : Fin n → ℝ) (H : ℝ)
    (d : Fin n → Fin n → ℝ) (r : Fin n → ℝ)
    (diag : ∀ i, d i i = 0)
    (pair : ∀ i j, i ≠ j → d i j = h i + h j)
    (radial : ∀ i, r i = h i - 2 * h i / n + H / (n : ℝ)^2) :
    (1/2 : ℝ) * (∑ i, ∑ j, d i j) - n * (∑ i, r i) = (∑ i, h i) - H := by
  have expand (i j : Fin n) :
      d i j = h i + h j - (if i = j then 2 * h j else 0) := by
    by_cases e : i = j
    · subst j
      rw [diag, if_pos rfl]
      ring
    · rw [pair i j e, if_neg e, sub_zero]
  have ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [expand, radial, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same statistic is always nonpositive in a real inner product
space, even in infinite dimension. -/
theorem variance_identity (y : Fin n → E) (z : E) :
    (1/2 : ℝ) * (∑ i, ∑ j, ‖y i - y j‖^2) - n * (∑ i, ‖y i - z‖^2) =
      -(‖∑ i, (y i - z)‖^2) := by
  have center (i j : Fin n) :
      ‖y i - y j‖^2 = ‖(y i - z) - (y j - z)‖^2 := by
    rw [sub_sub_sub_cancel_right]
  simp_rw [center]
  rw [← real_inner_self_eq_norm_sq (∑ i, (y i - z)), sum_inner]
  simp only [inner_sum]
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- A positive gap rules out every placement of these `n + 1` points. -/
theorem no_placement (hn : 0 < n) (h : Fin n → ℝ) (H : ℝ) (gap : H < ∑ i, h i) :
    ¬ ∃ (y : Fin n → E) (z : E),
      (∀ i j, i ≠ j → ‖y i - y j‖^2 = h i + h j) ∧
      (∀ i, ‖y i - z‖^2 = h i - 2 * h i / n + H / (n : ℝ)^2) := by
  rintro ⟨y, z, pair, radial⟩
  have eq := distance_gap hn h H (fun i j => ‖y i - y j‖^2) (fun i => ‖y i - z‖^2)
    (by simp) pair radial
  rw [variance_identity y z] at eq
  exact (sub_pos.mpr gap).not_ge (eq ▸ neg_nonpos.mpr (sq_nonneg _))

#print axioms distance_gap
#print axioms variance_identity
#print axioms no_placement

end Gaussian.Centroid
