import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilitySlab

/-! # The nonlinear triangle agrees from rest at every order but has different endpoint reports -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Triangle Real

theorem quarter :
    cos (3*(π/4)) = cos (5*(π/4)) ∧
    sin (3*(π/4)) = Real.sqrt 2 / 2 ∧ sin (5*(π/4)) = -(Real.sqrt 2 / 2) := by
  rw [show 3*(π/4) = π - π/4 by ring,show 5*(π/4) = π/4 + π by ring,
    cos_pi_sub,cos_add_pi,sin_pi_sub,sin_add_pi,sin_pi_div_four]
  exact ⟨rfl,rfl,rfl⟩

theorem rest_same :
    (fun x => ((spec 3).complete.atTime (π/4) (x,0)).1) =
    (fun x => ((spec 5).complete.atTime (π/4) (x,0)).1) :=
  funext (replace_rest ((spec 3).axis _ _ (resonant (by norm_num) sine3))
    ((spec 5).axis _ _ (resonant (by norm_num) sine5)) _ _ (spec 5).regular
    (Triangle.change _ _) quarter.1)

theorem strict_difference (B : ℝ) (hp : 0 < B) :
    ∃ y : Plane, (0,y,B) ∈ observation (Triangle.force 3) {π/4} ∧
      (0,y,B) ∉ observation (Triangle.force 5) {π/4} := by
  obtain ⟨y,hy,ey⟩ := axial_launch ((spec 3).axis _ _ (resonant (by norm_num) sine3))
    (spec 3).complete (π/4) hp
  refine ⟨y,hy,fun e => ?_⟩
  have t := axial_bound ((spec 5).axis _ _ (resonant (by norm_num) sine5)) (π/4) e
  change (5 * (⟪b,y⟫_ℝ - ⟪b,(0:Plane)⟫_ℝ * cos (5*(π/4))))^2 ≤ 2*B*sin (5*(π/4))^2 at t
  rw [inner_zero_right,zero_mul,sub_zero,ey,quarter.2.1,quarter.2.2] at t
  simp only [mul_pow,div_pow,neg_sq,Real.sq_sqrt hp.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at t
  linarith

theorem S1_counterexample :
    (∀ j, iteratedFDeriv ℝ j (fun x => ((spec 3).complete.atTime (π/4) (x,0)).1) 0 =
      iteratedFDeriv ℝ j (fun x => ((spec 5).complete.atTime (π/4) (x,0)).1) 0) ∧
    observation (Triangle.force 3) {π/4} ≠ observation (Triangle.force 5) {π/4} := by
  obtain ⟨_,hy,hz⟩ := strict_difference 1 one_pos
  exact ⟨fun j => by rw [rest_same],fun eq => hz (eq ▸ hy)⟩

assert_kernel_only quarter
assert_kernel_only rest_same
assert_kernel_only strict_difference
assert_kernel_only S1_counterexample
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
