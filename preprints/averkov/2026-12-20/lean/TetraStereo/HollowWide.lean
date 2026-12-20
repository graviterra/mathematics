import TetraStereo.HollowRestart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Numerical exclusion in rank three for denominator bounds at least three

All volumes here are ordinary lattice volumes. The final lemma takes the
covering, torus, chord and planar estimates as hypotheses. Its input α ≤ μ₃
is combined with μ₃ ≤ μ₂ + 1/L₃.
-/

namespace Hollow.Wide

def alpha (u : ℚ) := 1 - 1 / (8*u)
def rho (u : ℚ) := 1 + 4 / (5*u)
def phi (x : ℚ) := x^2 / (2*(x-1))

variable {u L μ J V D : ℚ}

theorem planar_gap (hu : 3 ≤ u)
    (hμ : μ < u/(u+2) + u*(u+2)/((u+1)*(u^2+u+1))) :
    μ < 1 - 1/(3*u) := by
  have h : 0 < u := by linarith
  apply hμ.trans_le
  field_simp
  linarith only [hu, mul_nonneg (sq_nonneg u) (mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ u+1 by linarith))]

/-- Convert the planar covering estimate and strict area threshold into
the input to planar_gap. -/
theorem planar_cover {B : ℚ} (hu : 3 ≤ u)
    (area : (u+1)*(u^2+u+1)/(2*u^2) < B)
    (cover : min μ (2/(1+2/u)) ≤ 1/(1+2/u) + (1+2/u)/(2*B)) :
    μ < u/(u+2) + u*(u+2)/((u+1)*(u^2+u+1)) := by
  have h : 0 < u := by linarith
  have hw : 0 < 1+2/u := add_pos zero_lt_one (div_pos (by norm_num) h)
  have bound : min μ (2/(1+2/u)) < u/(u+2) + u*(u+2)/((u+1)*(u^2+u+1)) := by
    apply cover.trans_lt
    have hv : 0 < (u+1)*(u^2+u+1)/(2*u^2) :=
      div_pos (by positivity) (by positivity)
    have less := div_lt_div_of_pos_left hw (mul_pos (by norm_num : (0:ℚ) < 2) hv)
      (mul_lt_mul_of_pos_left area (by norm_num : (0:ℚ) < 2))
    refine (add_lt_add_right less (1/(1+2/u))).trans_eq ?_
    field_simp
  have gap := planar_gap hu bound
  have cut : 1 < 2/(1+2/u) := by
    rw [lt_div_iff₀ hw]
    field_simp
    linarith
  rcases min_lt_iff.mp gap with left | right
  · have lt : μ < 1 := by linarith [div_pos zero_lt_one (show 0 < 3*u by positivity)]
    rwa [min_eq_left (lt.trans cut).le] at bound
  · linarith [div_pos zero_lt_one (show 0 < 3*u by positivity)]

theorem alpha_lower (hu : 3 ≤ u) : 23/24 ≤ alpha u := by
  have h : 0 < u := by linarith
  unfold alpha
  field_simp
  linarith

theorem diameter_upper (hu : 3 ≤ u) (hL : 0 < L)
    (hμ : μ < 1 - 1/(3*u)) (hr : alpha u ≤ μ + 1/L)
    (scale : J = alpha u * L) : J < 24*u/5 := by
  have h : 0 < u := by linarith
  have diff : alpha u - (1 - 1/(3*u)) = 5/(24*u) := by
    unfold alpha
    field_simp
    ring
  have step : 5/(24*u) < 1/L := by linarith only [diff,hμ,hr]
  rw [div_lt_div_iff₀ (by positivity) hL] at step
  have ha : alpha u < 1 := sub_lt_self _ (div_pos zero_lt_one (by positivity))
  rw [scale]
  linarith only [mul_lt_mul_of_pos_right ha hL, step]

theorem volume_lower (hu : 3 ≤ u) :
    489/100*u^2 < alpha u ^ 3 * u^2 / 6 * (u+2+2/u+1/u^2)^2 := by
  have h : 0 < u := by linarith
  have hb : 52/9 ≤ u+2+2/u+1/u^2 := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 9*u^2-7*u-3 by nlinarith)]
  have ha := pow_le_pow_left₀ (by norm_num) (alpha_lower hu) 3
  have hb' := pow_le_pow_left₀ (by norm_num) hb 2
  have hc := mul_le_mul ha hb' (by positivity) (by linarith only [ha])
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg u), pow_pos h 2]

/-- For the torus input take j equal to the integer part of J. -/
theorem diameter_lower (hu : 3 ≤ u) (hJ : 0 < J) (low : 489/100*u^2 < V)
    (diam : V ≤ J^3) (torus : 3 < J → ∃ j : ℚ, J-1 < j ∧ j*V ≤ J^3) :
    5*u/3 < J := by
  have hv : 27 < V := by nlinarith
  have h3 : 3 < J := by
    by_contra! h
    linarith only [hv, diam, pow_le_pow_left₀ hJ.le h 3]
  obtain ⟨j,lo,hi⟩ := torus h3
  have hj : 2*J/3 < j := by linarith
  have bound : 2*V/3 < J^2 := by
    apply (mul_lt_mul_iff_left₀ hJ).mp
    linarith only [hi, mul_lt_mul_of_pos_right hj (show 0 < V by linarith)]
  by_contra! h
  linarith only [low, bound, pow_le_pow_left₀ hJ.le h 2, sq_nonneg u]

theorem width_lower (hu : 3 ≤ u) (hJ : 5*u/3 < J) :
    rho u ≤ alpha u * (1-1/J) * (1+2/u) := by
  have h : 0 < u := by linarith
  have j : 0 < J := by linarith
  have hrec : 1/J < 3/(5*u) := (div_lt_div_iff₀ j (by positivity)).mpr (by linarith)
  have ha : 0 ≤ alpha u := by linarith only [alpha_lower hu]
  calc
    rho u ≤ alpha u * (1-3/(5*u)) * (1+2/u) := by
      unfold rho alpha
      field_simp
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hrec.le _) ha) (add_nonneg zero_le_one (div_nonneg (by norm_num) h.le))

theorem planar_upper (hu : 3 ≤ u) : phi (rho u) ≤ 361*u/360 := by
  have h : 0 < u := by linarith
  unfold phi rho
  rw [add_sub_cancel_left]
  field_simp
  nlinarith

theorem rank_three {B : ℚ} (hu : 3 ≤ u) (hL : 0 < L)
    (area : (u+1)*(u^2+u+1)/(2*u^2) < B)
    (cover : min μ (2/(1+2/u)) ≤ 1/(1+2/u) + (1+2/u)/(2*B)) (hr : alpha u ≤ μ + 1/L)
    (scale : J = alpha u * L)
    (vol : alpha u ^ 3 * u^2 / 6 * (u+2+2/u+1/u^2)^2 ≤ V)
    (diam : V ≤ J^3) (torus : 3 < J → ∃ j : ℚ, J-1 < j ∧ j*V ≤ J^3)
    (chord : 1 < J → 1 ≤ 3*(1-1/J)^2 → V ≤ J*D)
    (plane : ∀ x : ℚ, 1 < x → x ≤ 2 → x ≤ alpha u * (1-1/J) * (1+2/u) → D ≤ phi x) :
    False := by
  have h : 0 < u := by linarith
  have hJ : 0 < J := scale.symm ▸ mul_pos (by linarith only [alpha_lower hu]) hL
  have up := diameter_upper hu hL (planar_gap hu (planar_cover hu area cover)) hr scale
  have low := (volume_lower hu).trans_le vol
  have lower := diameter_lower hu hJ low diam torus
  have step : 1/J < 1/3 := (div_lt_div_iff₀ hJ (by norm_num)).mpr (by linarith)
  have c := chord (by linarith) (by nlinarith)
  have small : D ≤ 361*u/360 := by
    apply le_trans _ (planar_upper hu)
    apply plane _ _ _ (width_lower hu lower)
    · exact lt_add_of_pos_right _ (div_pos (by norm_num) (by positivity))
    · unfold rho
      field_simp
      linarith
  have hvol := c.trans (mul_le_mul_of_nonneg_left small hJ.le)
  linarith only [hvol, low, sq_nonneg u, mul_lt_mul_of_pos_right up (show 0 < 361*u/360 by exact div_pos (by positivity) (by norm_num))]

end Hollow.Wide

assert_kernel_only Hollow.Wide.planar_gap
assert_kernel_only Hollow.Wide.planar_cover
assert_kernel_only Hollow.Wide.alpha_lower
assert_kernel_only Hollow.Wide.diameter_upper
assert_kernel_only Hollow.Wide.volume_lower
assert_kernel_only Hollow.Wide.diameter_lower
assert_kernel_only Hollow.Wide.width_lower
assert_kernel_only Hollow.Wide.planar_upper
assert_kernel_only Hollow.Wide.rank_three
