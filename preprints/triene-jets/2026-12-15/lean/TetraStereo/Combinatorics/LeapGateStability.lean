import TetraStereo.Combinatorics.LeapGateChart

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Uniform correction of a signed ring from noisy affine readings.
No choice of a local inverse branch is assumed in this estimate. -/

theorem Signed.a_bound {p : V} (hp : Signed p) : |a p| ≤ 5/4 := by
  have h := frame_norm p
  rw [hp.1] at h
  exact (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (p 0),sq_nonneg (b p)]))

private theorem axis_branch {p : V} (hp : Signed p) (hh : 359/1000 ≤ p 0 ^2) :
    59/100 ≤ p 0 := by
  have e := sq_coords p
  rw [hp.1] at e
  have r := hp.2 1
  have s := hp.2 2
  norm_num [carrier,lift,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two] at r s
  have u : p 1 + p 2 ≤ 6/5 := by nlinarith [sq_nonneg (p 1-p 2)]
  have v : -(59/100 : ℝ) < p 0 := by linarith
  nlinarith

private theorem abs_diff {u v d : ℝ} (hd : 0 ≤ d)
    (hu : 1/2 ≤ u + v) (h : |u^2-v^2| ≤ d) : |u-v| ≤ 2*d := by
  have t := abs_le.mp h
  rw [abs_le]
  constructor
  · by_contra! g
    nlinarith [mul_lt_mul_of_pos_right g (show 0 < u+v by linarith)]
  · by_contra! g
    nlinarith [mul_lt_mul_of_pos_right g (show 0 < u+v by linarith)]

private theorem abs_sq_diff {u v d : ℝ} (h : |u-v| ≤ d) (k : |u+v| ≤ 2) :
    |u^2-v^2| ≤ 2*d := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul k h (abs_nonneg _) (by norm_num)

private theorem a_correct {p : V} (hp : Signed p) {t d : ℝ}
    (hd : 0 ≤ d) (hs : d < 1/1000)
    (hh : |H (measured p) - 9/25| ≤ d)
    (hx : |X (measured p) - t| ≤ d) :
    |p 0 - 3/5| ≤ 2*d ∧ |a p - t| ≤ 6*d := by
  rw [H_measured] at hh
  rw [X_measured] at hx
  have ep := axis_branch hp (by linarith [(abs_le.mp hh).1])
  have eu : |p 0 - 3/5| ≤ 2*d := abs_diff hd (by linarith) (by norm_num; exact hh)
  have av := mul_le_mul eu hp.a_bound (abs_nonneg _) (by linarith)
  rw [← abs_mul] at av
  refine ⟨eu,abs_le.mpr ?_⟩
  have av' := abs_le.mp av
  have hx' := abs_le.mp hx
  constructor <;> linarith

private theorem b_correct {p : V} (hp : Signed p) {t d : ℝ} (ht : |t| ≤ 1/8)
    (hd : 0 ≤ d) (hs : d < 1/1000)
    (hh : |H (measured p) - 9/25| ≤ d)
    (ha : |a p - t| ≤ 6*d) :
    |b p - √(1-t^2)| ≤ 42*d := by
  rw [H_measured] at hh
  have e := frame_norm p
  rw [hp.1] at e
  have ua : |a p| ≤ 1/5 := by
    have := abs_le.mp ha
    have := abs_le.mp ht
    exact abs_le.mpr (by constructor <;> linarith)
  have h' := abs_le.mp hh
  have ep := axis_branch hp (by linarith)
  have r := hp.2 0
  norm_num [carrier,lift,PiLp.inner_apply,Fin.sum_univ_succ,Matrix.cons_val_two] at r
  have eu : 0 < 7*b p - a p := by unfold a b; linarith
  have eb : 0 ≤ b p := by
    have d' := abs_le.mp ua
    have k := sq_le_sq.mpr (ua.trans (le_abs_self _))
    have v : -(1/5 : ℝ) ≤ b p := by linarith
    nlinarith
  have w := chart_radical ht
  have k := abs_le.mp (abs_sq_diff ha (by
    exact (abs_add_le _ _).trans (by linarith)))
  have h₂ : |b p ^2 - √(1-t^2)^2| ≤ 21*d := by
    rw [abs_le]
    constructor <;> linarith
  have d₂ := abs_diff (by linarith : 0 ≤ 21*d) (by linarith) h₂
  linarith

theorem gate_correct {p : V} (hp : Signed p) {t d : ℝ} (ht : |t| ≤ 1/8)
    (hd : 0 ≤ d) (hh : |H (measured p) - 9/25| ≤ d)
    (hx : |X (measured p) - t| ≤ d) :
    ‖p - chart t‖ ≤ 2000*d ∧ |S (measured p)-t^2| ≤ 2000*d := by
  rw [S_measured]
  by_cases hs : d < 1/1000
  · obtain ⟨he,ha⟩ := a_correct hp hd hs hh hx
    have hb := b_correct hp ht hd hs hh ha
    have hn := frame_sub p (chart t)
    rw [chart_zero,chart_a,chart_b] at hn
    have h₁ := sq_le_sq.mpr (he.trans (le_abs_self _))
    have h₂ := sq_le_sq.mpr (ha.trans (le_abs_self _))
    have h₃ := sq_le_sq.mpr (hb.trans (le_abs_self _))
    have h₄ := abs_sq_diff ha ((abs_add_le _ _).trans (by linarith [hp.a_bound]))
    exact ⟨by nlinarith [sq_nonneg d], by linarith⟩
  have h := norm_sub_le p (chart t)
  rw [hp.1,chart_unit ht] at h
  have ha := sq_le_sq.mpr (hp.a_bound.trans (le_abs_self _))
  have h₁ := sq_le_sq.mpr (ht.trans (le_abs_self _))
  exact ⟨by linarith, abs_le.mpr (by constructor <;> nlinarith [sq_nonneg t,sq_nonneg (a p)])⟩

theorem gate_unique {p : V} (hp : Signed p) {t : ℝ} (ht : |t| ≤ 1/8)
    (hh : H (measured p) = 9/25) (hx : X (measured p) = t) : p = chart t := by
  have h := (gate_correct hp ht (le_refl 0) (by rw [hh]; simp) (by rw [hx]; simp)).1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))

theorem chart_lipschitz {t u : ℝ} (ht : |t| ≤ 1/8) (hu : |u| ≤ 1/8) :
    ‖chart t - chart u‖ ≤ 2000*|t-u| :=
  (gate_correct (chart_signed ht) hu (abs_nonneg _) (by rw [chart_H,sub_self,abs_zero]; exact abs_nonneg _) (by simp)).1

theorem X_lipschitz {p q : V} (hp : Signed p) (hq : Signed q) :
    |X (measured p) - X (measured q)| ≤ 10*‖p-q‖ := by
  rw [X_measured,X_measured]
  have h₁ : |p 0 - q 0| ≤ ‖p-q‖ := by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (p-q) 0
  have h₂ : |a p - a q| ≤ 2*‖p-q‖ := by
    have hh := frame_sub p q
    exact abs_le.mpr (by constructor <;>
      nlinarith [sq_nonneg (p 0-q 0),sq_nonneg (b p-b q),norm_nonneg (p-q)])
  have he : |q 0| ≤ 1 := by
    simpa only [hq.1,Real.norm_eq_abs] using PiLp.norm_apply_le q 0
  have a₁ := mul_le_mul h₁ hp.a_bound (abs_nonneg _) (norm_nonneg _)
  have a₂ := mul_le_mul he h₂ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at a₁ a₂
  have g := abs_le.mp a₁
  have k := abs_le.mp a₂
  exact abs_le.mpr (by constructor <;> linarith [norm_nonneg (p-q)])

assert_kernel_only gate_correct
assert_kernel_only gate_unique
assert_kernel_only chart_lipschitz
assert_kernel_only X_lipschitz

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
