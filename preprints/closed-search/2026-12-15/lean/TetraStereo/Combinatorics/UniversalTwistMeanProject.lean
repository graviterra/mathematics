import TetraStereo.Combinatorics.UniversalTwistMean

/-! # A support gives a strict lower bound against the opposite end sum

Subtract the projection of the end sum on the supporting direction.
Its remainder has norm strictly below the end sum's common inner product
with either of its own two rays. -/
namespace TetraStereo.Combinatorics.Universal.Twist.Mean
open HexagonStrip
open scoped InnerProductSpace

variable {axis a b c d m : V}

theorem scale_pos (ha : Ray axis a) (hb : Ray axis b)
    (am : 0 < ⟪a,m⟫_ℝ) (bm : 0 < ⟪b,m⟫_ℝ) :
    0 < 1+⟪a,b⟫_ℝ := by
  have p : 0 < ‖a+b‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro e
    have t := inner_add_left a b m (𝕜:=ℝ)
    rw [e,inner_zero_left] at t
    linarith
  rw [norm_add_sq_real,ha.unit,hb.unit] at p
  linarith

theorem lower (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hm : Ray axis m)
    (am : 0 < ⟪a,m⟫_ℝ) (bm : 0 < ⟪b,m⟫_ℝ) (cm : 0 < ⟪c,m⟫_ℝ) :
    -(1+⟪a,b⟫_ℝ) < ⟪a+b,c⟫_ℝ := by
  let r := (a+b) - ⟪a+b,m⟫_ℝ • m
  have p := slope ne ha hb hm am bm
  have small : ‖r‖^2 < (1+⟪a,b⟫_ℝ)^2 := by
    unfold r
    rw [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,hm.unit,
      mul_one,sq_abs,real_inner_smul_right,ha.unit,hb.unit]
    linarith only [p]
  have h : ‖r‖ < 1+⟪a,b⟫_ℝ := lt_of_pow_lt_pow_left₀ 2 (scale_pos ha hb am bm).le small
  have q := abs_real_inner_le_norm r c
  rw [hc.unit,mul_one,abs_le] at q
  have t := q.1
  unfold r at t
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm c m] at t
  have u : 0 < ⟪a+b,m⟫_ℝ := by rw [inner_add_left]; exact add_pos am bm
  linarith only [h,t,mul_pos u cm]

theorem upper (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d) (hm : Ray axis m)
    (am : 0 < ⟪a,m⟫_ℝ) (bm : 0 < ⟪b,m⟫_ℝ) (cm : 0 < ⟪c,m⟫_ℝ) (dm : 0 < ⟪d,m⟫_ℝ)
    (sign : ⟪a+b,c+d⟫_ℝ ≤ 0) :
    ⟪a+b,c⟫_ℝ < 1+⟪a,b⟫_ℝ ∧ ⟪a+b,d⟫_ℝ < 1+⟪a,b⟫_ℝ := by
  rw [inner_add_right] at sign
  exact ⟨by linarith only [sign,lower ne ha hb hd hm am bm dm],
         by linarith only [sign,lower ne ha hb hc hm am bm cm]⟩

assert_kernel_only lower
assert_kernel_only upper
end TetraStereo.Combinatorics.Universal.Twist.Mean
