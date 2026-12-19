import TetraStereo.Combinatorics.QuarterTest
import Mathlib.Tactic.Ring

/-! Scalar consequences of the metric-balancing proof and the
mutual-information bound. They do not assume that every rational
rank structure has finite-dimensional approximations. -/
namespace Graviterra.BalancedScalar
open Graviterra.Quarter

theorem four_signs (a b c : ℝ) :
    ((a+b+c)^2 + (a-b-c)^2 + (-a+b-c)^2 + (-a-b+c)^2) / 4 =
      a^2 + b^2 + c^2 := by ring

theorem ceiling {β : ℝ} (ineq : (3*β/4)^2 ≤ (β - β^2/2)*(3/4)) :
    β ≤ 4/5 := by
  by_contra! h
  have hp : 0 < β := by linarith
  nlinarith only [ineq, mul_pos hp (sub_pos.mpr h)]

theorem no_balance :
    ¬ ((3*entropy/4)^2 ≤ (entropy - entropy^2/2)*(3/4)) :=
  fun h => (not_le_of_gt entropy_strict) (ceiling h)

theorem gap {v h : ℝ} (small : h < 1) (large : (4:ℝ)/5 < h)
    (lower : 1-h ≤ (1+h)*v) (upper : v ≤ 1-h) : 0 < v ∧ v < 1/4 := by
  constructor
  · by_contra! hn
    have p : 0 ≤ 1+h := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos p hn]
  · linarith

end Graviterra.BalancedScalar
#print axioms Graviterra.BalancedScalar.four_signs
#print axioms Graviterra.BalancedScalar.ceiling
#print axioms Graviterra.BalancedScalar.no_balance
#print axioms Graviterra.BalancedScalar.gap
