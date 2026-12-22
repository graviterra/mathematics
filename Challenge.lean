module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Slope

public section

/-!
# Sharp uncertainty between integer samples

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

This is the analytic part of *Prediction and fractional degree in Gaussian
rank geometry*. An admissible gain curve is convex, monotone and
1-Lipschitz, vanishes through 1 and has the prescribed integer readings.
Its rate is defined here by the cut of its zero set.

The two visible shares in the family sum to 5/6. At its ends these are
(5/12, 5/12) and (6/12, 4/12). A single reading recovers the larger
share throughout the family. The assertion concerns real functions.
Realizations by operators and conjugacies are separate questions.
-/

namespace Graviterra.Prediction

theorem sharp_band :
    let fits (f : ℝ → ℝ) := ConvexOn ℝ Set.univ f ∧ Monotone f ∧
      (∀ x y : ℝ, x ≤ y → f y - f x ≤ y - x) ∧
      (∀ x : ℝ, x ≤ 1 → f x = 0) ∧
      (∀ n : ℕ, f ((n : ℝ) + 1) = max (((n : ℝ) + 1) * (5/6) - 2) 0)
    let cut (f : ℝ → ℝ) (a : ℝ) := ∀ x, f x = 0 ↔ x * a ≤ 1
    let shares := Set.Icc (5/12 : ℝ) (1/2)
    let gain (a x : ℝ) := max (x * a - 1) 0 + max (x * (5/6 - a) - 1) 0
    let lower (x : ℝ) := max (x * (5/6) - 2) 0
    let upper (x : ℝ) := max (x * (1/2) - 1) 0 + max (x * (1/3) - 1) 0
    gain (5/12) = lower ∧ gain (1/2) = upper ∧
    (∀ a ∈ shares, fits (gain a) ∧ cut (gain a) a ∧
      a = (5/12) * (1 + gain a (12/5))) ∧
    (∀ a : ℝ, (∃ f, fits f ∧ cut f a) ↔ a ∈ shares) ∧
    (∀ x y : ℝ, (∃ f, fits f ∧ f x = y) ↔ y ∈ Set.Icc (lower x) (upper x)) ∧
    (∀ x y : ℝ, (∃ a ∈ shares, gain a x = y) ↔ y ∈ Set.Icc (lower x) (upper x)) ∧
    lower (12/5) = 0 ∧ upper (12/5) = 1/5 ∧
    (∀ x : ℝ, upper x - lower x ≤ 1/5 ∧ (upper x - lower x = 1/5 ↔ x = 12/5)) := by
  sorry

end Graviterra.Prediction
