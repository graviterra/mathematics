import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! # Growth rates for simultaneous Gaussian cuts

The number of cuts absorbs a tail of leading exponent −18n² while
the sum of the escape bounds retains exponent −5n².
-/

open Filter Topology Real
namespace Gaussian.Rates

/-- Only the bounds from index five onward are needed. -/
theorem squeeze {N p q e : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hN : ∀ n : ℕ, 5 ≤ n → exp (20 * (n : ℝ)^2) ≤ N n ∧ N n ≤ 2 * exp (20 * (n : ℝ)^2))
    (hp : ∀ n : ℕ, 5 ≤ n → c * exp (-((6 * (n : ℝ) + 1)^2) / 2) ≤ p n)
    (hq : ∀ n : ℕ, 5 ≤ n → 0 ≤ q n ∧ q n ≤ exp (-((n : ℝ)^2)))
    (he : ∀ n : ℕ, 5 ≤ n → 0 ≤ e n ∧ e n ≤ exp (-25 * (n : ℝ)^2)) :
    Tendsto q atTop (𝓝 0) ∧ Tendsto (fun n => N n * e n) atTop (𝓝 0) ∧
      Tendsto (fun n => N n * p n) atTop atTop := by
  have hzero : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have htwo := hzero.const_mul (2 : ℝ)
  rw [mul_zero] at htwo
  have htop : Tendsto (fun n : ℕ => c * exp (n : ℝ)) atTop atTop :=
    (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hsq (n : ℕ) (hn : 5 ≤ n) : 5 * (n : ℝ) ≤ (n : ℝ)^2 := by
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (eventually_atTop.mpr ⟨5, fun n hn => (hq n hn).1⟩) ?_
    refine eventually_atTop.mpr ⟨5, fun n hn => (hq n hn).2.trans (exp_le_exp.mpr ?_)⟩
    nlinarith [hsq n hn]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo
      (eventually_atTop.mpr ⟨5, fun n hn =>
        mul_nonneg ((exp_pos _).le.trans (hN n hn).1) (he n hn).1⟩) ?_
    refine eventually_atTop.mpr ⟨5, fun n hn => ?_⟩
    have h := mul_le_mul (hN n hn).2 (he n hn).2 (he n hn).1
      ((exp_pos _).le.trans ((hN n hn).1.trans (hN n hn).2))
    rw [mul_assoc, ← exp_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by nlinarith [hsq n hn])) (by norm_num))
  · refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨5, fun n hn => ?_⟩) htop
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h := mul_le_mul (hN n hn).1 (hp n hn) (mul_pos hc (exp_pos _)).le
      ((exp_pos _).le.trans (hN n hn).1)
    rw [mul_left_comm, ← exp_add] at h
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hsq n hn])) hc.le

#print axioms squeeze
end Gaussian.Rates
