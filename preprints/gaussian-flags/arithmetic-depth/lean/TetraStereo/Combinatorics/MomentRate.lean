import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar obstruction for the seven readings. All norms are normalized by
ambient dimension, so the squared norm of an individual reading is one. -/

namespace Graviterra.MomentRate
noncomputable section

theorem anchor {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a)
    (h : 7-4*Real.sqrt D ≤ 7*Real.sqrt (3*a)) (small : D ≤ 1/1024) :
    3025/9408 ≤ a := by
  have d : Real.sqrt D ≤ 1/32 := by
    nlinarith [Real.sq_sqrt hD]
  have s : 55/56 ≤ Real.sqrt (3*a) := by linarith
  nlinarith [Real.sq_sqrt (show 0 ≤ 3*a by positivity)]

/-- The incidence inequality excludes a large mean, even with imperfect balance. -/
theorem obstruction {a b c r : ℝ} (ha : 3025/9408 ≤ a) (hb : 3025/9408 ≤ b)
    (h2 : b ≤ 1)
    (balance : a+b+2*c ≤ 1/1024)
    (inc : -21*c ≤ r) (cs : r^2 ≤ 98*(1-a)*(1-b)) : False := by
  have m : (1-a)*(1-b) ≤ (1-3025/9408 : ℝ)*(1-3025/9408) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have k : 337/50 ≤ r := by linarith
  nlinarith only [m,cs,k, sq_nonneg (r - 337/50)]

/-- One polarity after taking a limit of balanced metrics. -/
theorem rate {D a r : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (h1 : a ≤ 1)
    (inc : 21*a ≤ r) (cs : r^2 ≤ 98*(1-a)*(1-a))
    (frame : 7-4*Real.sqrt D ≤ 7*Real.sqrt (3*a)) :
    1/1024 < D := by
  by_contra! small
  have u := anchor hD ha frame small
  exact obstruction (c := -a) (r := r) u u h1 (by linarith) (by linarith) cs

/-- Both polarities at a single approximately balanced metric. -/
theorem finite {D a b c r : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h2 : b ≤ 1) (balance : a+b+2*c ≤ 1/1024)
    (inc : -21*c ≤ r) (cs : r^2 ≤ 98*(1-a)*(1-b))
    (pos : 7-4*Real.sqrt D ≤ 7*Real.sqrt (3*a))
    (neg : 7-4*Real.sqrt D ≤ 7*Real.sqrt (3*b)) :
    1/1024 < D := by
  by_contra! small
  exact obstruction (anchor hD ha pos small) (anchor hD hb neg small) h2 balance inc cs

#print axioms rate
#print axioms finite
end
end Graviterra.MomentRate
