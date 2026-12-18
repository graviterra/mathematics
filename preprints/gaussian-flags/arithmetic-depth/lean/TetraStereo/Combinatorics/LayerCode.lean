import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite coding inequalities for the shifted-grid obstruction.
The grid integration and the rank comparisons are separate inputs.
-/
namespace Graviterra.LayerCode
open Finset Real
noncomputable section

def phi (p : ℝ) := -p * log p

/-- Pointwise comparison with the two-sided geometric law. -/
theorem point {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    phi p ≤ p * log 3 + p * k * log 2 + ((1 / 2) ^ k / 3 - p) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simp only [phi, neg_zero, zero_mul, add_zero, zero_add, sub_zero]
    positivity
  let z : ℝ := (1 / 2) ^ k / 3
  have hz : 0 < z := by unfold z; positivity
  have lz : log z = -(k:ℝ) * log 2 - log 3 := by
    unfold z
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_div one_ne_zero (by norm_num), Real.log_one]
    ring
  have b := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hz h)) h.le
  rw [Real.log_div hz.ne' h.ne', lz, mul_sub p (z / p), mul_div_cancel₀ _ h.ne'] at b
  change phi p ≤ p * log 3 + p * k * log 2 + (z - p)
  unfold phi
  linarith

theorem side (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (k n : ℕ) :
    (∑ i ∈ range n, phi (p i)) ≤
      (∑ i ∈ range n, p i) * log 3 +
      (∑ i ∈ range n, p i * ((i+k:ℕ):ℝ)) * log 2 +
      (2 * (1/2)^k / 3 - ∑ i ∈ range n, p i) := by
  have z := sum_le_sum (s := range n) fun i _ => point (hp i) (i+k)
  simp only [sum_add_distrib, sum_sub_distrib, pow_add, ← sum_mul] at z
  have h : (∑ i ∈ range n, (1/(2:ℝ))^i*(1/2)^k/3) =
      (∑ i ∈ range n, (1/(2:ℝ))^i)*(1/2)^k/3 := by
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [h] at z
  exact le_trans z (add_le_add le_rfl (sub_le_sub_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sum_geometric_two_le n) (by positivity))
      (by norm_num)) _))

/-- p lists masses for 0, 1, ..., and q for -1, -2, ...
The bound uses natural logarithms. Divide by log 2 for bits. -/
theorem residual (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (n : ℕ) (mass : (∑ i ∈ range n, p i) + (∑ i ∈ range n, q i) = 1) :
    (∑ i ∈ range n, phi (p i)) + (∑ i ∈ range n, phi (q i)) ≤ log 3 +
      ((∑ i ∈ range n, p i * i) + (∑ i ∈ range n, q i * ((i+1:ℕ):ℝ))) * log 2 := by
  have a := side p hp 0 n
  have b := side q hq 1 n
  rw [add_mul]
  simp only [Nat.add_zero, pow_zero] at a
  rw [pow_one] at b
  have e := congrArg (fun t : ℝ => t * log 3) mass
  dsimp at e
  rw [add_mul, one_mul] at e
  linarith

/-- The clipped scale integral dominates the smooth logarithmic test. -/
theorem clipped (x : ℝ) (h : 0 ≤ x) :
    log (1+x) ≤ if x ≤ 1 then x else 1 + log x := by
  split
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by linarith)]
  · rename_i hx
    have hx' : 0 < x := by linarith
    have h1 : 0 < 1+x := by linarith
    have b := Real.log_le_sub_one_of_pos (div_pos h1 hx')
    rw [Real.log_div h1.ne' hx'.ne'] at b
    have c : (1+x)/x ≤ 2 := (div_le_iff₀ hx').mpr (by linarith)
    linarith

/-- M is the mean log test, d the square root of selected defect,
and I the conditional information in bits. -/
theorem rate {M d I J r δ : ℝ} (move : M/8 ≤ J + 4*d/r)
    (code : J ≤ (I + log 3 / log 2)/2 + δ/r) :
    M ≤ 4*I + 4*(log 3 / log 2) + (8*δ+32*d)/r := by
  rw [add_div, show 8*δ/r = 8*(δ/r) by ring, show 32*d/r = 8*(4*d/r) by ring]
  linarith

#print axioms residual
#print axioms clipped
#print axioms rate
end
end Graviterra.LayerCode
