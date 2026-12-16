import TetraStereo.Combinatorics.UniversalTwistMeanAxis

/-! # Diagonal sums of four transverse inner products -/
namespace TetraStereo.Combinatorics.Universal.Twist.Mean
open HexagonStrip
open scoped InnerProductSpace

variable {axis a b c d m n : V}

theorem paired (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d) :
    ⟪a-b,c-d⟫_ℝ^2 * ((1+⟪a,b⟫_ℝ)*(1+⟪c,d⟫_ℝ)) =
    ⟪a+b,c+d⟫_ℝ^2 * ((1-⟪a,b⟫_ℝ)*(1-⟪c,d⟫_ℝ)) := by
  have ab : ⟪axis,a+b⟫_ℝ = 0 := by rw [inner_add_right,ha.orth,hb.orth,add_zero]
  have cd : ⟪axis,c-d⟫_ℝ = 0 := by rw [inner_sub_right,hc.orth,hd.orth,sub_zero]
  have e := transverse ne ab
    (show ⟪axis,c+d⟫_ℝ = 0 by rw [inner_add_right,hc.orth,hd.orth,add_zero]) cd
    (by rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq,hc.unit,hd.unit,real_inner_comm c d]; ring)
  have f := transverse ne cd ab
    (show ⟪axis,a-b⟫_ℝ = 0 by rw [inner_sub_right,ha.orth,hb.orth,sub_zero])
    (by rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq,ha.unit,hb.unit,real_inner_comm a b]; ring)
  rw [real_inner_comm (a+b) (c-d),real_inner_comm (a-b) (c-d)] at f
  have k : ⟪a-b,c-d⟫_ℝ^2 * ‖a+b‖^2 * ‖c+d‖^2 =
      ⟪a+b,c+d⟫_ℝ^2 * ‖a-b‖^2 * ‖c-d‖^2 := by
    linear_combination ‖c+d‖^2 * f - ‖a-b‖^2 * e
  simp only [norm_add_sq_real,norm_sub_sq_real,ha.unit,hb.unit,hc.unit,hd.unit] at k
  linarith only [k]

theorem budget (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d) (hm : Ray axis m) (hn : Ray axis n)
    (am : 0 < ⟪a,m⟫_ℝ) (bm : 0 < ⟪b,m⟫_ℝ) (cm : 0 < ⟪c,m⟫_ℝ) (dm : 0 < ⟪d,m⟫_ℝ)
    (an : 0 < ⟪a,n⟫_ℝ) (bn : 0 < ⟪b,n⟫_ℝ) (cn : ⟪c,n⟫_ℝ < 0) (dn : ⟪d,n⟫_ℝ < 0) :
    0 < ⟪a,b⟫_ℝ + ⟪c,d⟫_ℝ := by
  have l := contributes ne ha hb hm hn am bm an bn
  have r := contributes ne hc hd hm hn.neg cm dm (by rwa [inner_neg_right,neg_pos])
    (by rwa [inner_neg_right,neg_pos])
  rw [inner_neg_right] at r
  linarith

theorem diagonals (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d)
    (gap : 0 < ⟪a,b⟫_ℝ + ⟪c,d⟫_ℝ) (sign : 0 < ⟪a+b,c+d⟫_ℝ) :
    0 < ⟪a,c⟫_ℝ+⟪b,d⟫_ℝ ∧ 0 < ⟪a,d⟫_ℝ+⟪b,c⟫_ℝ := by
  have w := paired ne ha hb hc hd
  have y := abs_real_inner_le_norm a b
  have z := abs_real_inner_le_norm c d
  rw [ha.unit,hb.unit,one_mul,abs_le] at y
  rw [hc.unit,hd.unit,one_mul,abs_le] at z
  have bound : ⟪a-b,c-d⟫_ℝ^2 < ⟪a+b,c+d⟫_ℝ^2 := by
    have g : (1-⟪a,b⟫_ℝ)*(1-⟪c,d⟫_ℝ) < (1+⟪a,b⟫_ℝ)*(1+⟪c,d⟫_ℝ) := by linarith
    have h := mul_lt_mul_of_pos_left g (sq_pos_of_pos sign)
    rw [← w] at h
    exact lt_of_mul_lt_mul_right h (mul_nonneg (by linarith) (by linarith))
  have h := abs_lt_of_sq_lt_sq' bound sign.le
  simp only [inner_add_right,inner_add_left,inner_sub_left,inner_sub_right] at h
  constructor <;> linarith only [h.1,h.2]

assert_kernel_only paired
assert_kernel_only budget
assert_kernel_only diagonals
end TetraStereo.Combinatorics.Universal.Twist.Mean
