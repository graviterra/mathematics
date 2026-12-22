import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian thresholds along every prefix

The number of blocks costs only a logarithmic factor. The escape term
has a strictly negative exponent after multiplication by the prefix size.
For the independent list, even the density at the far endpoint of a unit
interval above the threshold suffices.
-/

noncomputable section
open Filter Topology Real
namespace Gaussian.Asymptotic

def level (α : ℝ) (n : ℕ) := α * √(log n)

theorem level_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 ≤ level α n :=
  mul_nonneg hα (sqrt_nonneg _)

private lemma log_tendsto : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem level_tendsto {α : ℝ} (hα : 0 < α) : Tendsto (level α) atTop atTop :=
  (tendsto_sqrt_atTop.comp log_tendsto).const_mul_atTop hα

private lemma level_sq (α : ℝ) (n : ℕ) : level α n ^ 2 = α ^ 2 * log n := by
  rw [level, mul_pow, sq_sqrt (log_natCast_nonneg n)]

private lemma blocks_rate {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ =>
      (1 + log ((n : ℝ) + 1) / log 2) * exp (-(level γ n ^ 2))) atTop (𝓝 0) := by
  have hd : 0 < log 2 := log_pos (by norm_num)
  have hlim : Tendsto (fun n : ℕ =>
      3 / log 2 * (log n * exp (-(γ ^ 2 * log n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, rpow_one, neg_mul, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (γ ^ 2)
        (sq_pos_of_pos hγ)).comp log_tendsto).const_mul (3 / log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    have : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by simp)
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg this hd.le)) (exp_pos _).le
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlo := log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hhi := log_le_log (by positivity : 0 < (n : ℝ) + 1)
    (show (n : ℝ) + 1 ≤ 2 * n by linarith)
  rw [log_mul (by norm_num) hn0.ne'] at hhi
  rw [level_sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  field_simp
  linarith

private lemma escapes_rate {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ => (n : ℝ) * exp (-(level β n ^ 2))) atTop (𝓝 0) := by
  have hd : 0 < β ^ 2 - 1 := by nlinarith
  refine (tendsto_exp_neg_atTop_nhds_zero.comp
    (log_tendsto.const_mul_atTop hd)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change exp (-((β ^ 2 - 1) * log n)) = _
  rw [level_sq, show -((β ^ 2 - 1) * log n) = log n + -(β ^ 2 * log n) by ring,
    exp_add, exp_log (Nat.cast_pos.mpr hn)]

/-- Joint upper estimate for all blocks met by the prefix. -/
theorem upper_rate {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ =>
      (1 + log ((n : ℝ) + 1) / log 2) * exp (-(level ((α - 1) / 2) n ^ 2)) +
      (n : ℝ) * exp (-((level α n - level ((α - 1) / 2) n) ^ 2))) atTop (𝓝 0) := by
  have hb := blocks_rate (show 0 < (α - 1) / 2 by linarith)
  have he := escapes_rate (show 1 < α - (α - 1) / 2 by linarith)
  simpa only [level, sub_mul, zero_add] using hb.add he

/-- The prefix size absorbs the lower bound obtained on a unit interval. -/
theorem lower_rate {α c : ℝ} (hα : 1 < α) (hα' : α < √2) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (c * exp (-((level α n + 1) ^ 2) / 2))) atTop atTop := by
  obtain ⟨β, hβ, hβ'⟩ := exists_between hα'
  have hα₀ : 0 ≤ α := by linarith
  have hβ₂ := (lt_sqrt (hα₀.trans hβ.le)).mp hβ'
  have hd : 0 < 1 - β ^ 2 / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ => c * exp ((1 - β ^ 2 / 2) * log n)) atTop atTop :=
    (tendsto_exp_atTop.comp (log_tendsto.const_mul_atTop hd)).const_mul_atTop hc
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_gt_atTop 0,
    (level_tendsto (sub_pos.mpr hβ)).eventually_ge_atTop 1] with n hn hg
  have hle : level α n + 1 ≤ level β n := by
    unfold level at hg ⊢
    rw [sub_mul] at hg
    linarith
  have hs := pow_le_pow_left₀ (add_nonneg (level_nonneg hα₀ n) zero_le_one) hle 2
  rw [level_sq] at hs
  rw [mul_left_comm (n : ℝ) c]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [show (1 - β ^ 2 / 2) * log n = log n + -(β ^ 2 * log n) / 2 by ring,
    exp_add, exp_log (Nat.cast_pos.mpr hn)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hs])) (Nat.cast_nonneg _)

/-- Missing all independent cuts has vanishing probability. -/
theorem miss_rate {p : ℕ → ℝ} (hp : ∀ n, p n ≤ 1)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop) :
    Tendsto (fun n : ℕ => (1 - p n) ^ n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp ht)
    (fun n => pow_nonneg (sub_nonneg.mpr (hp n)) n) ?_
  intro n
  change (1 - p n) ^ n ≤ exp (-((n : ℝ) * p n))
  rw [← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hp n)) (one_sub_le_exp_neg _) n

#print axioms level_nonneg
#print axioms level_tendsto
#print axioms upper_rate
#print axioms lower_rate
#print axioms miss_rate

end Gaussian.Asymptotic
