import TetraStereo.Gaussian.Normal
import TetraStereo.Gaussian.Asymptotic

/-! # The standard tail on a sparse sequence of prefixes

The comparison with the narrower Gaussian bounds the square of the tail.
At prefix length m⁴ the resulting exponential bound absorbs a factor of m.
-/

open Filter Topology Real
namespace Gaussian.Thin
open Asymptotic

private lemma upper_bound {a : ℝ} (ha : 2 ≤ a) :
    Tail.upper a ≤ exp (-(a ^ 2) / 2) := by
  have h := (Tail.gap_at ha).trans_le (Normal.common_upper (by linarith : 1 ≤ a))
  have he : exp (-(a ^ 2) / 2) ^ 2 = exp (-(a ^ 2)) := by
    rw [sq, ← exp_add, add_halves]
  nlinarith [sq_nonneg (Tail.upper a), exp_pos (-(a ^ 2) / 2)]

private lemma level_bound (α : ℝ) (n : ℕ) (hn : 2 ≤ level α n) :
    Tail.upper (level α n) ≤ exp (-(α ^ 2 * log n) / 2) := by
  have h := upper_bound hn
  rwa [level, mul_pow, sq_sqrt (log_natCast_nonneg n)] at h

theorem vanish {α : ℝ} (ha : 1 < α) :
    Tendsto (fun n : ℕ => Tail.upper (level α n)) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (hlog.const_mul_atTop (by positivity : 0 < α ^ 2 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => Normal.upper_nonneg _) ?_
  filter_upwards [(level_tendsto hα).eventually_ge_atTop 2] with n hn
  change Tail.upper (level α n) ≤ exp (-(α ^ 2 / 2 * log n))
  rw [show -(α ^ 2 / 2 * log n) = -(α ^ 2 * log n) / 2 by ring]
  exact level_bound α n hn

theorem thin {α : ℝ} (ha : 1 < α) :
    Tendsto (fun m : ℕ => (m : ℝ) * Tail.upper (level α (m ^ 4))) atTop (𝓝 0) := by
  have hα : 0 < α := by linarith
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (hlog.const_mul_atTop (by nlinarith : 0 < 2 * α ^ 2 - 1))
  have hp : Tendsto (fun m : ℕ => m ^ 4) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) (Normal.upper_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0,
    ((level_tendsto hα).comp hp).eventually_ge_atTop 2] with m hm hm'
  refine (mul_le_mul_of_nonneg_left (level_bound α (m ^ 4) hm') (Nat.cast_nonneg m)).trans ?_
  change _ ≤ exp (-((2 * α ^ 2 - 1) * log m))
  rw [Nat.cast_pow, log_pow,
    show -((2 * α ^ 2 - 1) * log m) = log m + -(α ^ 2 * ((↑(4 : ℕ) : ℝ) * log m)) / 2 by
      push_cast
      ring,
    exp_add, exp_log (Nat.cast_pos.mpr hm)]

#print axioms vanish
#print axioms thin
end Gaussian.Thin
