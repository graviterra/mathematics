import TetraStereo.Engine.RingRotorRefSharpResult

/-!
# A two-step recurrence for the response of a forced mode

Index j corresponds to exponent m = 2j+1. The reduction follows by
differentiating a cosine power twice, avoiding any truncation of a series.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

/-- Response to a cosine power in the 4 to 5 frequency ratio. -/
def R : ℕ → ℝ
| 0 => 1/9
| j+1 =>
  let m := 2*(j:ℝ)+3
  (16*m*(m-1)*R j - m)/(16*m^2-25)

theorem R_step (j : ℕ) :
    let m := 2*(j:ℝ)+3
    R (j+1) = (16*m*(m-1)*R j - m)/(16*m^2-25) := rfl

theorem R_five : R 2 = 223 / 5355 := by norm_num [R]

theorem R_thirteen : R 6 = 339927683 / 65236567431 := by norm_num [R]

theorem R_seventeen : R 8 = -202472964753 / 66765149746295 := by norm_num [R]

theorem neg_next (j : ℕ) (h : R j ≤ 0) : R (j+1) < 0 := by
  rw [R_step]
  have a : 3 ≤ 2*(j:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (by linarith)) h) (by linarith))) (by nlinarith)

theorem neg_after {j : ℕ} (h : 8 ≤ j) : R j < 0 := by
  induction j, h using Nat.le_induction with
  | base => rw [R_seventeen]; norm_num
  | succ j _ ih => exact neg_next j ih.le

theorem nonzero (r : ℕ) : R (2*r) ≠ 0 := by
  by_cases h : 4 ≤ r
  · exact (neg_after (by omega)).ne
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num [R]

theorem lower (j : ℕ) : -9/119 ≤ R j := by
  induction j with
  | zero => norm_num [R]
  | succ j ih =>
    by_cases h : 3 ≤ j
    · rw [R_step]
      have a : (3:ℝ) ≤ j := by exact_mod_cast h
      have b : 9 ≤ 2*(j:ℝ)+3 := by linarith
      rw [le_div_iff₀ (by nlinarith : 0 < 16*(2*(j:ℝ)+3)^2-25)]
      have e := mul_le_mul_of_nonneg_left ih
        (show 0 ≤ 16*(2*(j:ℝ)+3)*(2*j+3-1) from
          mul_nonneg (by positivity) (by linarith))
      linarith
    · have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases cases with rfl | rfl | rfl <;> norm_num [R]

def bracket (j : ℕ) := 36/625 + 171/100 * (21/100) * R j

theorem bracket_pos (j : ℕ) : 0 < bracket j := by
  unfold bracket
  linarith only [lower j]

assert_kernel_only R_five
assert_kernel_only R_thirteen
assert_kernel_only R_seventeen
assert_kernel_only nonzero
assert_kernel_only lower
assert_kernel_only bracket_pos

end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
