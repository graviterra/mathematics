import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Uniform spacing from positive integer resonances

Fix the numerator label. A different prime label raised to any positive
integer exponent misses that label by at least one. If the denominator
logarithm is large the ratio is already below one half. Otherwise the
integer gap gives an effective bound independent of the denominator label
and the exponent.
-/

namespace TetraStereo.Combinatorics.Universal.Price.Internal

private theorem log_step (x y : ℝ) (px : 0 < x) (h : x + 1 ≤ y) :
    1 / y ≤ Real.log y - Real.log x := by
  have py : 0 < y := by linarith
  have e := Real.log_le_sub_one_of_pos (div_pos px py)
  rw [Real.log_div px.ne' py.ne'] at e
  have b : x / y + 1 / y ≤ 1 := by
    rw [← add_div, div_le_iff₀ py, one_mul]
    exact h
  linarith

theorem nat_log_spacing (p m : ℕ) (hp : 0 < p) (hm : 0 < m) (ne : p ≠ m) :
    1 / ((p : ℝ) + 1) ≤ |Real.log p - Real.log m| := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  rcases lt_or_gt_of_ne ne with h|h
  · have h' : (p : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    have a := log_step _ _ pp (le_refl ((p : ℝ) + 1))
    have b := Real.log_le_log (by positivity) h'
    apply le_trans _ (neg_le_abs _)
    linarith only [a, b]
  have h' : (m : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt h
  exact (one_div_le_one_div_of_le pp (le_add_of_nonneg_right zero_le_one)).trans
    ((log_step _ _ mp h').trans (le_abs_self _))

theorem prime_spacing (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (k : ℕ) (pos : 0 < k) :
    1 / (2 * (p : ℝ) * (p + 1)) ≤ |Real.log p / Real.log q - k| := by
  have pp : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have pq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  by_cases h : 2 * Real.log p < Real.log q
  · have half : Real.log p / Real.log q < 1 / 2 := (div_lt_iff₀ pq).mpr (by linarith)
    have pk : 1 ≤ (k : ℝ) := by exact_mod_cast pos
    have bound : (2 : ℝ) ≤ 2 * p * (p + 1) := by nlinarith
    apply (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) bound).trans
    apply le_trans _ (neg_le_abs _)
    linarith only [half, pk]
  have distinct : p ≠ q ^ k := fun e =>
    ne (Nat.prime_eq_prime_of_dvd_pow hp hq (dvd_of_eq e))
  have gap := nat_log_spacing p (q ^ k) hp.pos (pow_pos hq.pos _) distinct
  rw [Nat.cast_pow, Real.log_pow] at gap
  have upper : Real.log q ≤ 2 * (p : ℝ) :=
    (le_of_not_gt h).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_self (Nat.cast_nonneg p)) (by norm_num))
  rw [div_sub' pq.ne', mul_comm (Real.log q), abs_div, abs_of_pos pq,
    mul_comm (2 * (p : ℝ)), ← div_div]
  exact div_le_div₀ (abs_nonneg _) gap pq upper

assert_kernel_only log_step
assert_kernel_only nat_log_spacing
assert_kernel_only prime_spacing

end TetraStereo.Combinatorics.Universal.Price.Internal
