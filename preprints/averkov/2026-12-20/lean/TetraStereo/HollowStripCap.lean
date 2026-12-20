import TetraStereo.HollowHalfSection

/-! An affine support at the midpoint of a symmetric interval.
The symmetric endpoint profiles have equal moments. Convexity bounds
every admissible slope by their convex combination. -/
open Set MeasureTheory

namespace Hollow.Strip

theorem support {q : ℝ → ℝ} (nonneg : ∀ t, 0 ≤ q t)
    (mix : ∀ x ∈ Ico (-1:ℝ) 0, ∀ y ∈ Ioc (0:ℝ) 1,
      y*q x - x*q y ≤ (y-x)*q 0) :
    ∃ c ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (-1:ℝ) 1,
      q t ≤ q 0 * (c * (1+t) + (1-c) * (1-t)) := by
  rcases (nonneg 0).eq_or_lt with h|h
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,fun t ht => ?_⟩
    rw [← h,zero_mul]
    rcases lt_trichotomy t 0 with neg|rfl|pos
    · have g := mix t ⟨ht.1,neg⟩ 1 ⟨zero_lt_one,le_rfl⟩
      rw [← h,mul_zero] at g
      linarith only [g,mul_nonpos_of_nonpos_of_nonneg neg.le (nonneg 1)]
    · exact h.ge
    · have g := mix (-1) ⟨le_rfl,by norm_num⟩ t ⟨pos,ht.2⟩
      rw [← h,mul_zero] at g
      linarith only [g,mul_nonneg pos.le (nonneg (-1))]
  let f := fun x : ℝ => q (x-1)/q 0
  have one : f 1 ≤ 1 := by simp [f,h.ne']
  have pair : ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ioc (1:ℝ) 2,
      (b-1)*f a + (1-a)*f b ≤ b-a := by
    intro a ha b hb
    have g := mix (a-1) ⟨by linarith [ha.1],by linarith [ha.2]⟩
      (b-1) ⟨by linarith [hb.1],by linarith [hb.2]⟩
    unfold f
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h]
    linarith only [g]
  obtain ⟨k,_,line⟩ := Chord.support (by norm_num : (1:ℝ)<2) one pair
  have p (x) : 0 ≤ f x := div_nonneg (nonneg _) h.le
  have lo := (p 0).trans (line 0 ⟨le_rfl,by norm_num⟩)
  have hi := (p 2).trans (line 2 ⟨by norm_num,le_rfl⟩)
  refine ⟨(1-k)/2,⟨by linarith,by linarith⟩,fun t ht => ?_⟩
  have a := line (t+1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  unfold f at a
  rw [add_sub_cancel_right,div_le_iff₀ h] at a
  linarith only [a]

theorem integrated {q : ℝ → ℝ} (n : ℕ) (nonneg : ∀ t, 0 ≤ q t)
    (mix : ∀ x ∈ Ico (-1:ℝ) 0, ∀ y ∈ Ioc (0:ℝ) 1,
      y*q x - x*q y ≤ (y-x)*q 0)
    (it : IntervalIntegrable (fun x => q x ^ n) volume (-1) 1) :
    (∫ t in (-1:ℝ)..1, q t ^ n) ≤ q 0 ^ n * (2^(n+1) / ((n:ℝ)+1)) := by
  obtain ⟨c,hc,bd⟩ := support nonneg mix
  have pair (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      q t ^ n ≤ q 0 ^ n * (c*(1+t)^n + (1-c)*(1-t)^n) := by
    have g := (convexOn_pow (𝕜 := ℝ) n).2
      (show 1+t ∈ Ici (0:ℝ) from by change 0 ≤ 1+t;linarith [ht.1])
      (show 1-t ∈ Ici (0:ℝ) from sub_nonneg.mpr ht.2)
      hc.1 (sub_nonneg.mpr hc.2) (add_sub_cancel _ _)
    simp only [smul_eq_mul] at g
    refine le_trans (pow_le_pow_left₀ (nonneg t) (bd t ht) n) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left g (pow_nonneg (nonneg 0) _)
  have a : (∫ t in (-1:ℝ)..1, (1+t)^n) = 2^(n+1) / ((n:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_add_left (fun x => x^n),integral_pow]
    norm_num
  have b : (∫ t in (-1:ℝ)..1, (1-t)^n) = 2^(n+1) / ((n:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x^n),integral_pow]
    norm_num
  refine le_trans (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ)≤1) it
    (Continuous.intervalIntegrable (by fun_prop) _ _) pair) ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,a,b]
  exact le_of_eq (by ring)

end Hollow.Strip
assert_kernel_only Hollow.Strip.support
assert_kernel_only Hollow.Strip.integrated
#print axioms Hollow.Strip.integrated
