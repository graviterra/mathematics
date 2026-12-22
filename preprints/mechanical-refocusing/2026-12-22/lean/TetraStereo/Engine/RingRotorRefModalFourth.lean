import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPolarize

/-! # A single fourth degree rank test propagates to all even powers -/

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

variable {κ : Type} {d : κ → ι → ℝ} {S C : κ → ℝ → ℝ} {w : κ → ℝ}

structure Waves (w : κ → ℝ) (S C : κ → ℝ → ℝ) : Prop where
  flow : ∀ i, Motion (fun x => w i*x) (S i) (C i)
  start : ∀ i, S i 0 = 0
  velocity : ∀ i, C i 0 = 1

theorem Waves.pos (a : Waves w S C) (i : κ) : Continuous (S i) :=
  continuous_iff_continuousAt.mpr fun t => ((a.flow i).position t).continuousAt

theorem Waves.vel (a : Waves w S C) (i : κ) : Continuous (C i) :=
  continuous_iff_continuousAt.mpr fun t => ((a.flow i).velocity t).continuousAt

def trace (C : κ → ℝ → ℝ) (d : κ → ι → ℝ) (a : κ) (i : ι) (t : ℝ) := C a t * d a i

theorem Waves.exists (w : κ → ℝ) : ∃ S C, Waves w S C := by
  choose S C a b c using fun i => linear_response (w i • ContinuousLinearMap.id ℝ ℝ) (1:ℝ)
  exact ⟨S,C,c,a,b⟩

/-- Powers of arbitrary sums of resting modes suffice. Each passage to a
lower degree costs two position slots and appends a square to the weight. -/
theorem FourthRank.powers (rank : FourthRank d) (a : Waves w S C) (hh : 0 < h)
    (B : (ι → ℝ → ℝ) → Prop)
    (base : ∀ k, B (trace C d k)) (ct : ∀ u, B u → ∀ i, Continuous (u i))
    (step : ∀ u, B u → ∀ k s, B (fun i t => u i t + s * trace C d k i t))
    (n : ℕ) (c : ι → ℝ) (W : ℝ → ℝ) (cw : Continuous W) (w0 : W 0 = 1)
    (hz : ∀ b u, B u → (∫ t in (0:ℝ)..h, (S b (h-t)^2 * W t^2) *
      ∑ i, c i * (d b i)^2 * (u i t)^(2*(n+1))) = 0) :
    ∀ i, c i = 0 := by
  induction n generalizing c W with
  | zero =>
    apply rank c
    intro k b
    have h1 := hz b _ (base k)
    have hw : Continuous (fun t => W t * C k t) := cw.mul (a.vel k)
    have e := Radial.cross_positive hh (a.flow b) (a.velocity b)
      (by decide : Even 2) hw (by simp [w0,a.velocity])
    apply (mul_eq_zero.mp _).resolve_left e.ne'
    rw [← intervalIntegral.integral_mul_const]
    refine Eq.trans (intervalIntegral.integral_congr ?_) h1
    intro t _
    simp only [Finset.mul_sum,trace]
    exact Finset.sum_congr rfl fun i _ => by ring
  | succ n ih =>
    have hz' (k : κ) : ∀ i, c i * (d k i)^2 = 0 := by
      apply ih (fun i => c i * (d k i)^2) (fun t => W t * C k t)
        (cw.mul (a.vel k)) (by simp [w0,a.velocity])
      intro b u hu
      have c1 : Continuous (fun t => S b (h-t)^2 * W t^2) :=
        (((a.pos b).comp (continuous_const.sub continuous_id')).pow 2).mul (cw.pow 2)
      have e := polarize (2*(n+1)) h c1 (ct u hu)
        (v := trace C d k) (fun i => (a.vel k).mul continuous_const)
        (c := fun i => c i * (d b i)^2) (fun s => by
          rw [show 2*(n+1)+2 = 2*(n+1+1) by omega]
          exact hz b _ (step u hu k s))
      refine Eq.trans (intervalIntegral.integral_congr ?_) e
      intro t _
      simp only [Finset.mul_sum,trace]
      exact Finset.sum_congr rfl fun i _ => by ring
    apply rank c
    intro k b
    simp [hz' b]

assert_kernel_only Waves.exists
assert_kernel_only FourthRank.powers
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
