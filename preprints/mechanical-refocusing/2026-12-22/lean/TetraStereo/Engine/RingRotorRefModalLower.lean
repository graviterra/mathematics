import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalWindow

/-! # A uniform lower bound on the mixed response coefficient -/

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

theorem power_floor (q : Motion (fun x => w*x) S C) (s0 : S 0 = 0)
    (c0 : C 0 = 1) (hw : -Ω^2 ≤ w) (ho : 0 < Ω) (hm : 0 < m)
    (ht : 0 ≤ t) (hsmall : Ω*t*√m ≤ 1) : 1/2 ≤ C t^m := by
  have hg := cosine_floor q s0 c0 hw ht
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu := (le_mul_of_one_le_right (mul_nonneg ho.le ht) (one_le_sqrt.mpr hn)).trans hsmall
  have h₂ : -2 ≤ C t-1 := by
    nlinarith only [hg,pow_le_pow_left₀ (mul_nonneg ho.le ht) hu 2]
  have bern := one_add_mul_le_pow h₂ m
  rw [show 1 + (C t - 1) = C t by ring] at bern
  have sq := pow_le_pow_left₀ (by positivity) hsmall 2
  rw [mul_pow,sq_sqrt (by positivity)] at sq
  nlinarith only [bern,sq,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) m)]

/-- Quantitative Lemma 9. Only the two tested eigenvalues need a lower bound.
No spectral gaps or nonreturn assumptions enter the estimate. -/
theorem cross_bound (hh : 0 < h) (hm : Even m) (hp : 0 < m)
    (p : Motion (fun x => w*x) S C) (s0 : S 0 = 0) (c0 : C 0 = 1)
    (q : Motion (fun x => a*x) R B) (r0 : R 0 = 0) (b0 : B 0 = 1)
    (ho : 0 < Ω) (hw : -Ω^2 ≤ w) (ha : -Ω^2 ≤ a) :
    19 * (min h (1/(Ω*√m)))^3 / 480 ≤
      ∫ t in (0:ℝ)..h, S (h-t)^2 * B t^m := by
  let k := min h (1/(Ω*√m))
  have hk : 0 ≤ k := le_min hh.le (by positivity)
  have hu : k ≤ h := min_le_left _ _
  have hb : Ω*k*√m ≤ 1 := by
    rw [mul_comm Ω k,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hp
  have hl := (le_mul_of_one_le_right (mul_nonneg ho.le hk) (one_le_sqrt.mpr hn)).trans hb
  have cS : Continuous S := continuous_iff_continuousAt.mpr fun t => (p.position t).continuousAt
  have cB : Continuous B := continuous_iff_continuousAt.mpr fun t => (q.velocity t).continuousAt
  refine le_trans (b := ∫ t in (0:ℝ)..k, S (h-t)^2 * (1/2)) ?_ ?_
  · rw [intervalIntegral.integral_mul_const]
    change 19*k^3/480 ≤ _
    linarith only [impulse_window p s0 c0 hw ho hk hu hl]
  refine le_trans (b := ∫ t in (0:ℝ)..k, S (h-t)^2 * B t^m) ?_ ?_
  · refine intervalIntegral.integral_mono_on hk
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    refine mul_le_mul_of_nonneg_left (power_floor q r0 b0 ha ho hp ht.1 ?_) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 ho.le)
      (sqrt_nonneg _)).trans hb
  exact intervalIntegral.integral_mono_interval le_rfl hk hu
    (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (hm.pow_nonneg _))
    (Continuous.intervalIntegrable (by fun_prop) _ _)

assert_kernel_only power_floor
assert_kernel_only cross_bound
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
