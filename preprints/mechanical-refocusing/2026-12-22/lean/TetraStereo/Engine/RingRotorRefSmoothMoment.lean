import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFifthScale

/-!
# Joint regularity of the scaled bond terms

The positive softening radius keeps both denominators nonzero even at zero scale.
The squared norm and its square are analytic through bond coincidence.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open scoped ContDiff
open Refocus

variable {ι X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]

namespace Bond
variable (b : Bond X Y)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem analytic_scaled_radius :
    ContDiff ℝ ω (fun z : ℝ × X => b.r (z.1 • z.2)) := by
  have ha := b.ha
  have hr : ContDiff ℝ ω b.r :=
    ((b.J.contDiff.norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity)
  exact hr.comp (contDiff_fst.smul contDiff_snd)

theorem analytic_remainder : ContDiff ℝ ω (Function.uncurry b.remainder) := by
  have hr := b.analytic_scaled_radius
  have hJ : ContDiff ℝ ω (fun z : ℝ × X => b.J z.2) := b.J.contDiff.comp contDiff_snd
  have hp (z : ℝ × X) : b.a * b.r (z.1 • z.2) * (b.r (z.1 • z.2) + b.a) ≠ 0 := by
    have ha := b.ha
    have h := b.positive (z.1 • z.2)
    positivity
  exact ((contDiff_const.mul (hJ.norm_sq ℝ)).div
    ((contDiff_const.mul hr).mul (hr.add contDiff_const)) hp).smul
      (b.J.adjoint.contDiff.comp hJ)

theorem analytic_fifth : ContDiff ℝ ω (Function.uncurry b.fifth) := by
  have hr := b.analytic_scaled_radius
  have hJ : ContDiff ℝ ω (fun z : ℝ × X => b.J z.2) := b.J.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ω (fun z : ℝ × X => ‖b.J z.2‖^4) := by
    simpa only [← pow_mul] using (hJ.norm_sq ℝ).pow 2
  have hp (z : ℝ × X) :
      2*b.a^3*b.r (z.1 • z.2)*(b.r (z.1 • z.2)+b.a)^2 ≠ 0 := by
    have ha := b.ha
    have h := b.positive (z.1 • z.2)
    positivity
  exact (((contDiff_const.mul h4).mul (hr.add contDiff_const)).div
    ((contDiff_const.mul hr).mul ((hr.add contDiff_const).pow 2)) hp).smul
      (b.J.adjoint.contDiff.comp hJ)

end Bond

variable (I : Finset ι) (e : ι → Bond X Y)

theorem analytic_cubicPart : ContDiff ℝ ω (Function.uncurry (cubicPart I e)) := by
  unfold Function.uncurry cubicPart
  exact ContDiff.sum fun i _ => (e i).analytic_remainder

theorem analytic_quintic : ContDiff ℝ ω (Function.uncurry (quintic I e)) := by
  unfold Function.uncurry quintic
  exact ContDiff.sum fun i _ => (e i).analytic_fifth

theorem smooth_cubicPart : ContDiff ℝ 1 (Function.uncurry (cubicPart I e)) :=
  (analytic_cubicPart I e).of_le le_top

theorem smooth_quintic : ContDiff ℝ 1 (Function.uncurry (quintic I e)) :=
  (analytic_quintic I e).of_le le_top

theorem mixed_odd (H : X →L[ℝ] X) (x : X) :
    mixed I e H (-x) = -mixed I e H x := by
  have hf (i : ι) : (e i).force (-x) = -(e i).force x := by
    simp only [Bond.force, Bond.r, map_neg, norm_neg, smul_neg, neg_add]
  simp only [mixed, Finset.sum_apply, map_neg, hf, Finset.sum_neg_distrib, neg_add]

assert_kernel_only Bond.analytic_scaled_radius
assert_kernel_only Bond.analytic_remainder
assert_kernel_only Bond.analytic_fifth
assert_kernel_only analytic_cubicPart
assert_kernel_only analytic_quintic
assert_kernel_only smooth_cubicPart
assert_kernel_only smooth_quintic
assert_kernel_only mixed_odd

end TetraStereo.Engine.RingSaddle.Passage
end
