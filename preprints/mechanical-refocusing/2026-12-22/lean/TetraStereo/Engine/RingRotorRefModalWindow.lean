import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalWave

/-! # Phase-independent lower bound on terminal impulse energy -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {m : ℕ} {S C R B : ℝ → ℝ} {w l a b Ω : ℝ}
open Real

theorem phase_window (ha : 0 < a) (hl : 0 ≤ l) (hsmall : a*l ≤ 1) (h : ℝ) :
    19*l^3/240 ≤ ∫ t in (0:ℝ)..l, (sin (a*(h-t))/a)^2 := by
  have d (t : ℝ) : HasDerivAt (fun t => (2*a*t+sin (2*(a*(h-t))))/(4*a^3))
      ((sin (a*(h-t))/a)^2) t := by
    have g : HasDerivAt (fun u => 2*(a*(h-u))) (-(2*a)) t := by
      convert (((hasDerivAt_id' t).const_sub h).const_mul a).const_mul 2 using 1
      ring
    convert ((((hasDerivAt_id' t).const_mul (2*a)).add g.sin).div_const (4*a^3)) using 1
    rw [cos_two_mul]
    field_simp
    nlinarith only [sin_sq_add_cos_sq (a*(h-t))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _),← sub_div]
  have z := sin_sub_sin (2*(a*h)) (2*(a*(h-l)))
  rw [show (2*(a*h)-2*(a*(h-l)))/2 = a*l by ring] at z
  have hg := sine_gap (mul_nonneg ha.le hl) hsmall ((2*(a*h)+2*(a*(h-l)))/2)
  rw [le_div_iff₀ (by positivity),sub_zero]
  nlinarith only [z,hg]

theorem impulse_window (q : Motion (fun x => w*x) S C) (s0 : S 0 = 0)
    (c0 : C 0 = 1) (hw : -Ω^2 ≤ w) (ho : 0 < Ω) (hl : 0 ≤ l) (ht : l ≤ h)
    (hsmall : Ω*l ≤ 1) :
    19*l^3/240 ≤ ∫ t in (0:ℝ)..l, S (h-t)^2 := by
  rcases le_or_gt 0 w with hz | hz
  · have cs : Continuous S := continuous_iff_continuousAt.mpr fun t => (q.position t).continuousAt
    have d (x : ℝ) : HasDerivAt (fun t => -(l-t)^3/3) ((l-x)^2) x := by
      convert ((((hasDerivAt_id' x).const_sub l).pow 3).neg.div_const 3) using 1
      norm_num
    refine le_trans (b := ∫ t in (0:ℝ)..l, (l-t)^2) ?_ ?_
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      nlinarith only [pow_nonneg hl 3]
    refine intervalIntegral.integral_mono_on hl
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht'
    exact pow_le_pow_left₀ (sub_nonneg.mpr ht'.2) ((show l-t ≤ h-t by linarith).trans
      (growing q s0 c0 hz (sub_nonneg.mpr (ht'.2.trans ht))).1) _
  have hs : (√(-w))^2 = -w := sq_sqrt (by linarith)
  have ha := sqrt_pos.mpr (neg_pos.mpr hz)
  have hu : √(-w) ≤ Ω := by nlinarith
  have ze : w = -(√(-w))^2 := by rw [hs,neg_neg]
  simp only [fun t => (oscillatory q s0 c0 ha ze t).1]
  exact phase_window ha hl ((mul_le_mul_of_nonneg_right hu hl).trans hsmall) h

assert_kernel_only phase_window
assert_kernel_only impulse_window
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
