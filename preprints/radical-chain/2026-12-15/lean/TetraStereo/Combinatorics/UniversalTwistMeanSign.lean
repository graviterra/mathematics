import TetraStereo.Combinatorics.UniversalTwistMeanOrder

/-! # The sign of the sum of the smallest and largest cross products -/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Twist.Mean
open HexagonStrip
open scoped InnerProductSpace
variable {axis a b c d : V}

def low (a b c d : V) : ℝ := min (min ⟪a,c⟫_ℝ ⟪b,d⟫_ℝ) (min ⟪a,d⟫_ℝ ⟪b,c⟫_ℝ)
def high (a b c d : V) : ℝ := max (max ⟪a,c⟫_ℝ ⟪b,d⟫_ℝ) (max ⟪a,d⟫_ℝ ⟪b,c⟫_ℝ)

private theorem neg_max (x y : ℝ) : -max x y = min (-x) (-y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h,min_eq_right (neg_le_neg h)]
  · rw [max_eq_left h,min_eq_left (neg_le_neg h)]

private theorem neg_min (x y : ℝ) : -min x y = max (-x) (-y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
  · rw [min_eq_right h,max_eq_right (neg_le_neg h)]

theorem low_neg : low a b (-c) (-d) = -high a b c d := by
  simp only [low,high,inner_neg_right,neg_max]

theorem high_neg : high a b (-c) (-d) = -low a b c d := by
  simp only [low,high,inner_neg_right,neg_min]

theorem cross_pos (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d)
    (gap : 0 < ⟪a,b⟫_ℝ + ⟪c,d⟫_ℝ) (sign : 0 < ⟪a+b,c+d⟫_ℝ) :
    0 < low a b c d + high a b c d := by
  obtain ⟨u,v⟩ := diagonals ne ha hb hc hd gap sign
  have x : ⟪a,c⟫_ℝ ≤ high a b c d := le_max_of_le_left (le_max_left _ _)
  have y : ⟪b,d⟫_ℝ ≤ high a b c d := le_max_of_le_left (le_max_right _ _)
  have z : ⟪a,d⟫_ℝ ≤ high a b c d := le_max_of_le_right (le_max_left _ _)
  have w : ⟪b,c⟫_ℝ ≤ high a b c d := le_max_of_le_right (le_max_right _ _)
  have t : -high a b c d < low a b c d := by
    simp only [low,lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  linarith

theorem cross_zero (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d)
    (gap : 0 < ⟪a,b⟫_ℝ + ⟪c,d⟫_ℝ) (sign : ⟪a+b,c+d⟫_ℝ = 0) :
    low a b c d + high a b c d = 0 := by
  have y := abs_real_inner_le_norm a b
  have z := abs_real_inner_le_norm c d
  rw [ha.unit,hb.unit,one_mul,abs_le] at y
  rw [hc.unit,hd.unit,one_mul,abs_le] at z
  have k := paired ne ha hb hc hd
  rw [sign,zero_pow (by decide : 2 ≠ 0),zero_mul] at k
  have h := (mul_eq_zero.mp k).resolve_right
    (mul_pos (show 0 < 1+⟪a,b⟫_ℝ by linarith) (show 0 < 1+⟪c,d⟫_ℝ by linarith)).ne'
  have s := sq_eq_zero_iff.mp h
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at s sign
  have ac : ⟪a,c⟫_ℝ = -⟪b,d⟫_ℝ := by linarith only [s,sign]
  have ad : ⟪a,d⟫_ℝ = -⟪b,c⟫_ℝ := by linarith only [s,sign]
  have e : low a b c d = -high a b c d := by
    simp only [low,high,ac,ad,neg_max,neg_neg,min_comm,min_left_comm,min_assoc]
  rw [e,neg_add_cancel]

theorem cross_sign (ne : axis ≠ 0) (ha : Ray axis a) (hb : Ray axis b)
    (hc : Ray axis c) (hd : Ray axis d)
    (gap : 0 < ⟪a,b⟫_ℝ + ⟪c,d⟫_ℝ) :
    (0 < low a b c d + high a b c d ↔ 0 < ⟪a+b,c+d⟫_ℝ) ∧
    (low a b c d + high a b c d = 0 ↔ ⟪a+b,c+d⟫_ℝ = 0) ∧
    (low a b c d + high a b c d < 0 ↔ ⟪a+b,c+d⟫_ℝ < 0) := by
  rcases lt_trichotomy ⟪a+b,c+d⟫_ℝ 0 with h|h|h
  · have t := cross_pos ne ha hb hc.neg hd.neg
      (by rwa [inner_neg_left,inner_neg_right,neg_neg])
      (by rw [← neg_add,inner_neg_right,neg_pos]; exact h)
    rw [low_neg,high_neg] at t
    have u : low a b c d + high a b c d < 0 := by linarith
    exact ⟨iff_of_false u.not_gt h.not_gt,iff_of_false u.ne h.ne,iff_of_true u h⟩
  · rw [cross_zero ne ha hb hc hd gap h,h]
    simp
  · have u := cross_pos ne ha hb hc hd gap h
    exact ⟨iff_of_true u h,iff_of_false u.ne' h.ne',iff_of_false u.not_gt h.not_gt⟩

assert_kernel_only cross_sign
end TetraStereo.Combinatorics.Universal.Twist.Mean
