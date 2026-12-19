import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Metric consequences for two-by-two subgrids. No assertion of
existence of a filtration or a vector-space representation. -/
namespace Graviterra.GridMetric
variable {S : Type*} (d : S → S → ℝ)

/-- A center at squared distance 1/4 bounds a squared side by one. -/
theorem side {a b : ℝ} (ha : a^2 = 1/4) (hb : b^2 = 1/4)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ a+b) : s^2 ≤ 1 := by
  nlinarith [sq_nonneg (a-b),mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ a+b+s by linarith)]

/-- Midpoint inequalities along one diagonal, and the triangle bound
along the other, give an exact distance on every edge. -/
theorem rectangle (x y z w m : S)
    (mx : d y m ^ 2 ≤ (d x y ^ 2 + d y z ^ 2)/2 - d x z ^ 2/4)
    (mw : d w m ^ 2 ≤ (d z w ^ 2 + d w x ^ 2)/2 - d x z ^ 2/4)
    (tria : d y w ≤ d y m + d w m) (nn : 0 ≤ d y w)
    (diag₁ : d x z ^ 2 = 2) (diag₂ : d y w ^ 2 = 2)
    (xy : d x y ^ 2 ≤ 1) (yz : d y z ^ 2 ≤ 1)
    (zw : d z w ^ 2 ≤ 1) (wx : d w x ^ 2 ≤ 1) :
    d x y ^ 2 = 1 ∧ d y z ^ 2 = 1 ∧ d z w ^ 2 = 1 ∧ d w x ^ 2 = 1 := by
  have aux : d y w ^ 2 ≤ 2*(d y m^2 + d w m^2) := by
    nlinarith only [sq_nonneg (d y m - d w m), mul_nonneg (sub_nonneg.mpr tria)
      (show 0 ≤ d y m + d w m + d y w by linarith)]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem forced_overlap {s b : ℝ} (metric : s^2 = 2+2-2*b) (eq : s^2 = 1) :
    b = 3/2 := by linarith

/-- 72 comparisons of two 2k-planes. A graph projection of rank r
corresponds to overlap 2k-r. -/
theorem normalized_bound {k totalRank average : ℝ}
    (pos : 0 < k) (gap : 37*k ≤ totalRank)
    (law : 72*k*average = 144*k - totalRank) :
    average ≤ 3/2 - 1/72 := by
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left h pos]

end Graviterra.GridMetric
#print axioms Graviterra.GridMetric.side
#print axioms Graviterra.GridMetric.rectangle
#print axioms Graviterra.GridMetric.forced_overlap
#print axioms Graviterra.GridMetric.normalized_bound
