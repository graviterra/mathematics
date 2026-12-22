import TetraStereo.Engine.RingRotorRefFourierRatios

/-!
# A sharp support-independent bound relative to the force coefficient
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff


/-- Width of the gap from the limiting response at exponent 2j+1. -/
def gap (j : ℕ) := R j + 1/16

theorem gap_step (j : ℕ) : let m := 2*(j:ℝ)+3
    gap (j+1) = (16*m*(m-1)*gap j - 25/16)/(16*m^2-25) := by
  intro m
  have hm : 3 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hd : 0 < 16*m^2-25 := by nlinarith
  unfold gap
  rw [R_step]
  change (16*m*(m-1)*R j-m)/(16*m^2-25) + 1/16 = _
  field_simp
  ring

theorem gap_pos (j : ℕ) : 0 < gap j := by
  unfold gap
  linarith [envelope j,show 0 < 1/(8*(2*(j:ℝ)+1)) by positivity]

private theorem upper_factor (m : ℝ) (hm : 3 ≤ m) :
    (m+3)*(16*m*(m-1)/(16*m^2-25))^2 ≤ m+1 := by
  have hd : 0 < 16*m^2-25 := by nlinarith
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hd _)]
  have h : 0 ≤ m-3 := by linarith
  have i : 0 ≤ 480*(m-3)^3 + 2752*(m-3)^2 + 4177*(m-3) + 1348 := by positivity
  linarith only [i]

private theorem lower_factor (m : ℝ) (hm : 3 ≤ m) :
    m-2 ≤ m*(16*m*(m-1)/(16*m^2-25))^2 := by
  have hd : 0 < 16*m^2-25 := by nlinarith
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hd _)]
  have h : 0 ≤ m-3 := by linarith
  have i : 0 ≤ 1056*(m-3)^3 + 7904*(m-3)^2 + 18287*(m-3) + 13487 := by positivity
  linarith only [i]

theorem upper_square (j : ℕ) : (2*(j:ℝ)+4)*(gap j)^2 ≤ (25/72)^2 := by
  induction j with
  | zero => norm_num [gap,R]
  | succ j ih =>
    let m : ℝ := 2*(j:ℝ)+3
    have hm : 3 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd : 0 < 16*m^2-25 := by nlinarith
    have h : gap (j+1) ≤ 16*m*(m-1)/(16*m^2-25)*gap j := by
      rw [gap_step]
      change (16*m*(m-1)*gap j - 25/16)/(16*m^2-25) ≤ _
      field_simp
      linarith
    rw [show 2*((j+1:ℕ):ℝ)+4 = m+3 by unfold m; push_cast; ring]
    rw [show 2*(j:ℝ)+4 = m+1 by unfold m; ring] at ih
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gap_pos (j+1)).le h 2) (by linarith : 0 ≤ m+3)) ?_
    rw [mul_pow,← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (upper_factor m hm) (sq_nonneg _)) ih

theorem lower_square (j : ℕ) :
    (7/144)^2 ≤ (2*(j:ℝ)+1)*(gap j - 1/(8*(2*(j:ℝ)+1)))^2 := by
  induction j with
  | zero => norm_num [gap,R]
  | succ j ih =>
    let m : ℝ := 2*(j:ℝ)+3
    have hm : 3 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hp : 0 < m := by linarith
    have hf : 0 < m-2 := by linarith
    have hd : 0 < 16*m^2-25 := by nlinarith
    have h : 16*m*(m-1)/(16*m^2-25)*(gap j - 1/(8*(m-2))) ≤ gap (j+1)-1/(8*m) := by
      rw [gap_step]
      change _ ≤ (16*m*(m-1)*gap j - 25/16)/(16*m^2-25) - _
      field_simp
      nlinarith
    rw [show 2*((j+1:ℕ):ℝ)+1 = m by unfold m; push_cast; ring]
    rw [show 2*(j:ℝ)+1 = m-2 by unfold m; ring] at ih
    have h0 : 0 ≤ 16*m*(m-1)/(16*m^2-25)*(gap j - 1/(8*(m-2))) := by
      refine mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) hd.le) ?_
      rw [show m-2 = 2*(j:ℝ)+1 by unfold m; ring]
      unfold gap
      linarith [envelope j]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) hp.le)
    rw [mul_pow,← mul_assoc]
    exact le_trans ih (mul_le_mul_of_nonneg_right (lower_factor m hm) (sq_nonneg _))

theorem gap_zero : Tendsto gap atTop (𝓝 0) := by
  have a : Tendsto (fun j : ℕ => 2*(j:ℝ)+4) atTop atTop :=
    tendsto_atTop_mono (fun j => show (j:ℝ) ≤ 2*(j:ℝ)+4 by
      linarith [Nat.cast_nonneg (α := ℝ) j]) tendsto_natCast_atTop_atTop
  have b := (a.const_div_atTop ((25/72:ℝ)^2)).sqrt
  rw [Real.sqrt_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b (fun j => (gap_pos j).le) ?_
  intro j
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact upper_square j

/-- The lower constant for the normalized resting signal is attained as
a limit when the number of scales grows. -/
theorem sharp_relative : Tendsto (fun r : ℕ => bracket (2*r)/2) atTop (𝓝 (9/512)) := by
  have h : Tendsto (fun r : ℕ => 2*r) atTop atTop := tendsto_atTop_mono
    (fun r => show r ≤ 2*r by omega) tendsto_id
  have t := ((gap_zero.comp h).const_mul (3591/20000)).const_add (9/512)
  rw [mul_zero,add_zero] at t
  apply t.congr
  intro r
  simp only [Function.comp_apply,gap,bracket]
  ring

assert_kernel_only lower_square
assert_kernel_only upper_square
assert_kernel_only sharp_relative
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
