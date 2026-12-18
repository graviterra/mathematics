import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One-way rectangles in the two shifted grids. The estimates across
    grid scales are analytic inputs, not produced by this module. -/
namespace Graviterra.ShiftCost
open Matrix Real
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem project (s : ι → Prop) [DecidablePred s] :
    (diagonal (fun i => if s i then (1 : ℚ) else 0)).rank = Fintype.card {i // s i} := by
  rw [rank_diagonal]
  have h : (fun i => (if s i then (1:ℚ) else 0) ≠ 0) = s := by funext i; simp
  exact Fintype.card_congr (Equiv.cast (congrArg Subtype h))

theorem rectangle (M : Matrix ι ι ℚ) (s t : ι → Prop) [DecidablePred s] [DecidablePred t]
    (h : ∀ i j, M i j ≠ 0 → s i ∧ t j) :
    M.rank ≤ min (Fintype.card {i // s i}) (Fintype.card {i // t i}) := by
  let P := diagonal (fun i => if s i then (1 : ℚ) else 0)
  let Q := diagonal (fun i => if t i then (1 : ℚ) else 0)
  have a : P*M = M := by
    ext i j
    by_cases z : M i j = 0
    · simp [P,diagonal_mul,z]
    simp [P,diagonal_mul,(h i j z).1]
  have b : M*Q = M := by
    ext i j
    by_cases z : M i j = 0
    · simp [Q,mul_diagonal,z]
    simp [Q,mul_diagonal,(h i j z).2]
  have l := rank_mul_le_left P M
  have r := rank_mul_le_right M Q
  rw [a,show P.rank = _ from project s] at l
  rw [b,show Q.rank = _ from project t] at r
  exact le_min l r

theorem logLower : 24/35 ≤ log 2 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  let y : ℝ := 24 / (35 * 64)
  have e : 24/35 = (64:ℕ)*y := by unfold y; norm_num
  rw [e,Real.exp_nat_mul]
  have h : exp y ≤ 1/(1-y) :=
    Real.exp_bound_div_one_sub_of_interval (by unfold y; norm_num) (by unfold y; norm_num)
  apply le_trans (pow_le_pow_left₀ (Real.exp_pos y).le h 64)
  unfold y
  norm_num

/-- D denotes normalized error. W denotes the small absolute mesh
    obtained by compactness. H uses bits and log is the natural logarithm. -/
theorem exponent {D W H : ℝ} (hd : 0 < D) (hw : 0 < W) (hh : 0 ≤ H)
    (integral : 5/48 * (log W - log D/2) ≤ H/2 + 8) :
    W^2 * exp (-(768/5)) * (2:ℝ)^(-14*H) ≤ D := by
  have e := mul_le_mul_of_nonneg_right logLower hh
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ = exp (2*log W - 768/5 + log 2 * (-14*H)) := by
      rw [Real.exp_add,sub_eq_add_neg,Real.exp_add,two_mul,Real.exp_add,Real.exp_log hw]
      ring
    _ ≤ exp (log D) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_log hd

/-- The shared-coordinate comparison removes the collision factor.
Here C absorbs the finite boundary terms in the integrated estimate. -/
theorem weighted {D H C : ℝ} (hd : 0 < D) (hh : 0 ≤ H)
    (integral : -log D / 16 ≤ H/2 + C) :
    exp (-16*C) * (2:ℝ)^(-12*H) ≤ D := by
  have e := mul_le_mul_of_nonneg_right logLower hh
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show -16*C + log 2 * (-12*H) ≤ log D by linarith)).trans
    (Real.exp_log hd).le

#print axioms weighted
#print axioms rectangle
#print axioms logLower
#print axioms exponent
end
end Graviterra.ShiftCost
