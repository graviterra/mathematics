import TetraStereo.Engine.RingRotorRefFourierNinth

/-!
# A lower envelope and projective injectivity of the two signals
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff


/-- The response stays strictly above -1/16. The additional rational term
supplies enough slack to close the induction uniformly in the exponent. -/
theorem envelope (j : ℕ) :
    -1/16 + 1/(8*(2*(j:ℝ)+1)) ≤ R j := by
  induction j with
  | zero => norm_num [R]
  | succ j ih =>
    rw [R_step]
    let m : ℝ := 2*(j:ℝ)+3
    have h : 3 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hp : 0 < m := by linarith
    have hd : 0 < 16*m^2-25 := by nlinarith
    rw [show 2*((j+1:ℕ):ℝ)+1 = m by unfold m; push_cast; ring]
    rw [show 2*(j:ℝ)+1 = m-2 by unfold m; ring] at ih
    change -1/16 + 1/(8*m) ≤ (16*m*(m-1)*R j-m)/(16*m^2-25)
    rw [le_div_iff₀ hd]
    have e := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ 16*m*(m-1) from mul_nonneg (by positivity) (by linarith))
    have f : 0 < m-2 := by linarith
    refine le_trans ?_ (sub_le_sub e (le_refl m))
    field_simp
    nlinarith

theorem strict : StrictAnti R := by
  apply strictAnti_nat_of_succ_lt
  intro j
  rw [R_step]
  let m : ℝ := 2*(j:ℝ)+3
  have h : 3 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
  have e : -1/16 < R j := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (envelope j)
  change (16*m*(m-1)*R j-m)/(16*m^2-25) < R j
  rw [div_lt_iff₀ (by nlinarith : 0 < 16*m^2-25)]
  nlinarith [mul_pos (show 0 < 16*m-25 by linarith) (show 0 < R j + 1/16 by linarith)]

theorem rest_envelope (j : ℕ) :
    9/512 + 3591/(160000*(2*(j:ℝ)+1)) ≤ bracket j/2 := by
  unfold bracket
  have e : 3591/(160000*(2*(j:ℝ)+1)) =
      3591/20000 * (1/(8*(2*(j:ℝ)+1))) := by field_simp; ring
  rw [e]
  linarith [envelope j]

theorem eliminate (j : ℕ) (α : ℝ) :
    rest j α + 171*π/50 * entry j α = 18*π^2/625 * α := by
  unfold entry rest bracket
  ring

/-- The pair of normalized coefficients determines its index even when an
unknown common scale multiplies both entries. -/
theorem projective {j k : ℕ} {α β : ℝ} (ha : α ≠ 0) (hb : β ≠ 0) :
    entry j α * rest k β = entry k β * rest j α ↔ j = k := by
  have nz : (-21/400)*(18/625)*π^3*α*β ≠ 0 := by
    have := Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ this)) ha) hb
  have e : entry j α * rest k β - entry k β * rest j α =
      (-21/400)*(18/625)*π^3*α*β*(R j - R k) := by
    unfold entry rest bracket
    ring
  rw [← sub_eq_zero,e,mul_eq_zero,or_iff_right nz,sub_eq_zero,strict.injective.eq_iff]

assert_kernel_only envelope
assert_kernel_only strict
assert_kernel_only rest_envelope
assert_kernel_only eliminate
assert_kernel_only projective
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
