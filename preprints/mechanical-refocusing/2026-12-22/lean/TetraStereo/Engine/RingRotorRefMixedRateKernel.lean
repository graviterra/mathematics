import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateSample
import TetraStereo.Engine.RingRotorRefMixedRateBinomial

/-! # Nonzero row factors and the two-mode mixed matrix -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate

open Set Filter Asymptotics Endpoint Refocus Modal Stability
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {v : κ → X} {w : κ → ℝ} {d : κ → ι → ℝ}
    {y : ι → Y} {S C : κ → ℝ → ℝ} {F G : X → X} {j l : ℕ}

open scoped Classical

def factor (S C : κ → ℝ → ℝ) (h : ℝ) (j : ℕ) (a c b : κ) :=
  (((2*(j+1)).choose (step a c) : ℕ) : ℝ) * coeff j * (2*(j:ℝ)+3) *
    ∫ t in (0:ℝ)..h, S b (h-t)^2 * (C a t ^ j * C c t)^2

def matrix (d : κ → ι → ℝ) (S C : κ → ℝ → ℝ) (h : ℝ) (j : ℕ) (q : Test κ) (i : ι) :=
  factor S C h j q.1 q.2.1 q.2.2 * (d q.1 i)^(2*j) * (d q.2.2 i)^2 * (d q.2.1 i)^2

theorem step_le (a c : κ) (j : ℕ) : step a c ≤ 2*(j+1) := by
  unfold step
  split <;> omega

theorem factor_ne (wave : Waves w S C) (hh : 0 < h) (j : ℕ) (a c b : κ) :
    factor S C h j a c b ≠ 0 := by
  have p : 0 < (((2*(j+1)).choose (step a c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (step_le a c j)
  have ct : Continuous (fun t => C a t ^ j * C c t) := ((wave.vel a).pow j).mul (wave.vel c)
  have pos := Radial.cross_positive hh (wave.flow b) (wave.velocity b)
    (by decide : Even 2) ct (by simp [wave.velocity])
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero p.ne' (coeff_ne j)) (by positivity)) pos.ne'

omit [Fintype ι] in
theorem trace_product (C : κ → ℝ → ℝ) (d : κ → ι → ℝ) (j : ℕ) (a c : κ) (i : ι) (t : ℝ) :
    (Modal.trace C d c i t)^(step a c) * (Modal.trace C d a i t)^(2*(j+1)-step a c) =
      (C a t ^ j * C c t)^2 * (d a i)^(2*j) * (d c i)^2 := by
  unfold step Modal.trace
  split
  · subst c
    simp only [Nat.sub_zero,pow_zero,one_mul]
    ring
  · rw [show 2*(j+1)-2 = 2*j by omega]
    ring

theorem extracted (wave : Waves w S C) (d : κ → ι → ℝ) (M : ι → ℝ)
    (j : ℕ) (a c b : κ) (h : ℝ) :
    extract (step a c) (fun s => ∫ t in (0:ℝ)..h, S b (h-t)^2 * ∑ i, amp j d b M i *
      (Modal.trace C d a i t + s * Modal.trace C d c i t)^(2*(j+1))) =
      ∑ i, matrix d S C h j (a,c,b) i * M i := by
  have ct : Continuous (fun t => S b (h-t)^2) :=
    ((wave.pos b).comp (continuous_const.sub continuous_id')).pow 2
  have ca (a : κ) (i : ι) : Continuous (Modal.trace C d a i) := (wave.vel a).mul continuous_const
  rw [binomial_integral ct (ca a) (ca c) _ (step_le a c j)]
  let Z := ∑ i, amp j d b M i * (d a i)^(2*j) * (d c i)^2
  have e (t : ℝ) : S b (h-t)^2 * (∑ i, amp j d b M i * Modal.trace C d c i t ^ step a c *
        Modal.trace C d a i t ^ (2*(j+1)-step a c)) =
      S b (h-t)^2 * (C a t ^ j * C c t)^2 * Z := by
    unfold Z
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc (amp _ _ _ _ _),trace_product]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_mul_const]
  unfold Z
  simp only [Finset.mul_sum,matrix,factor,amp]
  exact Finset.sum_congr rfl fun i _ => by ring

assert_kernel_only step_le
assert_kernel_only factor_ne
assert_kernel_only trace_product
assert_kernel_only extracted
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
