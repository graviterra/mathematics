import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorColorMapFlow

/-!
# A cutoff for bounded-time continuation
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Metric
open scoped NNReal
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {B R : ℝ} {A : ℝ → Y →L[ℝ] Y}


def taper (B : ℝ) (z : Y) := max (min (B + 1 - ‖z‖) 1) 0

omit [NormedSpace ℝ Y] in
theorem taper_eq {x : Y} (h : ‖x‖ ≤ B) : taper B x = 1 := by
  simp [taper, min_eq_right (show 1 ≤ B + 1 - ‖x‖ by linarith)]

omit [NormedSpace ℝ Y] in
theorem taper_off {x : Y} (h : B + 1 ≤ ‖x‖) : taper B x = 0 :=
  max_eq_right ((min_le_left _ _).trans (sub_nonpos.mpr h))

omit [NormedSpace ℝ Y] in
theorem taper_le (B : ℝ) (x : Y) : ‖taper B x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,taper,abs_of_nonneg (le_max_right _ _)]
  exact max_le (min_le_right _ _) zero_le_one

omit [NormedSpace ℝ Y] in
theorem taper_lip (B : ℝ) : LocallyLipschitz (taper (Y := Y) B) := by
  have h : ContDiff ℝ 1 (fun r : ℝ => B + 1 - r) := contDiff_const.sub contDiff_id
  exact ((h.locallyLipschitz.comp lipschitzWith_one_norm.locallyLipschitz).min_const 1).max_const 0

omit [NormedSpace ℝ Y] in
theorem taper_mul {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : ℝ) {g : Y → Z} (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => taper B x • g x) := by
  have h : ContDiff ℝ 1 (fun q : ℝ × Z => q.1 • q.2) := contDiff_fst.smul contDiff_snd
  exact h.locallyLipschitz.comp ((taper_lip B).prodMk hg)

def clip (B : ℝ) (x : Y) := taper B x • x

theorem clip_eq {x : Y} (h : ‖x‖ ≤ B) : clip B x = x := by simp [clip,taper_eq h]

theorem clip_norm (B : ℝ) (x : Y) : ‖clip B x‖ ≤ ‖x‖ := by
  rw [clip, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (taper_le _ _)

theorem clip_bound (hb : 0 ≤ B) (x : Y) : ‖clip B x‖ ≤ B + 1 := by
  rcases le_total ‖x‖ (B + 1) with h | h
  · exact (clip_norm _ _).trans h
  simp [clip,taper_off h,show 0 ≤ B + 1 by linarith]

assert_kernel_only taper_lip
assert_kernel_only taper_mul
assert_kernel_only clip_eq
assert_kernel_only clip_norm
assert_kernel_only clip_bound

end TetraStereo.Engine.RingSaddle.Passage
end
