import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeMixed

/-!
# Two harmonic forces with different centres

The frequency-two reference is a split force with no bonds. The
frequency-one competitor is shifted to have equilibrium at one.
Their phases agree at 2π. At π only the reference returns every launch.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Shifted

open Set Real Census
open scoped InnerProductSpace

def reference : ℝ →L[ℝ] ℝ := (-4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
def rival (x : ℝ) := 1 - x
def potential (x : ℝ) := (x - 1)^2 / 2
def times : Set ℝ := {π, 2*π}

theorem reference_apply (x : ℝ) : reference x = -4*x := rfl

theorem reference_split : Split reference (quadratic reference) reference 0 := by
  have hs : reference.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪reference x,y⟫_ℝ = ⟪x,reference y⟫_ℝ
    simp [reference_apply]
    ring
  have hm := mixed_split (∅ : Finset Empty)
    (fun i => (i.elim : Bond ℝ ℝ)) reference hs
  unfold mixed energy detector at hm
  simpa using hm

theorem reference_analytic : AnalyticOnNhd ℝ reference univ :=
  fun _ _ => reference.analyticAt _

theorem rival_analytic : AnalyticOnNhd ℝ rival univ :=
  fun _ _ => analyticAt_const.sub analyticAt_id

theorem rival_work : Work rival potential := by
  intro x
  rw [hasFDerivAt_iff_hasDerivAt]
  convert (((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2 using 1
  simp [rival]

theorem reference_motion (x u : ℝ) :
    Motion reference (Spring.position 2 x u) (Spring.velocity 2 x u) := by
  have h : (reference : ℝ → ℝ) = Spring.force 2 := by
    funext y
    norm_num [reference_apply,Spring.force]
  rw [h]
  exact Spring.motion (by norm_num) x u

theorem rival_motion (x u : ℝ) :
    Motion rival (fun t => 1 + Spring.position 1 (x-1) u t) (Spring.velocity 1 (x-1) u) := by
  have m := Spring.motion one_ne_zero (x-1) u
  refine ⟨fun t => (m.position t).const_add 1,fun t => ?_⟩
  simpa [rival,Spring.force] using m.velocity t

theorem rival_complete : Complete rival := by
  intro x u
  exact ⟨_,_,by simp [Spring.position],by simp [Spring.velocity],rival_motion x u⟩

theorem reference_phase (x u t : ℝ) :
    reference_split.complete.atTime t (x,u) = (Spring.position 2 x u t,Spring.velocity 2 x u t) := by
  have he := reference_split.complete.actual reference_split.regular (reference_motion x u) t
  simpa [Complete.atTime,Spring.position,Spring.velocity] using he

theorem rival_phase (x u t : ℝ) :
    rival_complete.atTime t (x,u) =
      (1 + Spring.position 1 (x-1) u t,Spring.velocity 1 (x-1) u t) := by
  have he := rival_complete.actual rival_analytic.contDiff (rival_motion x u) t
  simpa [Complete.atTime,Spring.position,Spring.velocity] using he

theorem reference_samples {t : ℝ} (ht : t ∈ times) (x u : ℝ) :
    reference_split.complete.atTime t (x,u) = (x,u) := by
  rw [reference_phase]
  rcases (show t = π ∨ t = 2*π by simpa [times] using ht) with rfl|rfl
  · simp [Spring.position,Spring.velocity]
  · norm_num [Spring.position,Spring.velocity,sin_two_mul,cos_two_mul]

theorem rival_pi (x u : ℝ) : rival_complete.atTime π (x,u) = (2-x,-u) := by
  rw [rival_phase]
  simp [Spring.position,Spring.velocity]
  ring

theorem rival_two_pi (x u : ℝ) : rival_complete.atTime (2*π) (x,u) = (x,u) := by
  rw [rival_phase]
  simp [Spring.position,Spring.velocity]

assert_kernel_only reference
assert_kernel_only rival
assert_kernel_only potential
assert_kernel_only times
assert_kernel_only reference_apply
assert_kernel_only reference_split
assert_kernel_only reference_analytic
assert_kernel_only rival_analytic
assert_kernel_only rival_work
assert_kernel_only reference_motion
assert_kernel_only rival_motion
assert_kernel_only rival_complete
assert_kernel_only reference_phase
assert_kernel_only rival_phase
assert_kernel_only reference_samples
assert_kernel_only rival_pi
assert_kernel_only rival_two_pi

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Shifted
end
