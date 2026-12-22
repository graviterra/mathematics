import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumePolar
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Ellipsoid integrals from spherical averages
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem angular_ball [Nontrivial X] {f : X → ℝ} (c : Continuous f)
    (h : ∀ r : ℝ, 0 < r → angular f r ≤ 0) (E : ℝ) :
    (∫ x, {x | kinetic x < E}.indicator f x) ≤ 0 := by
  let S : Set X := {x | kinetic x < E}
  have i : Integrable (S.indicator f) := by
    have k : Continuous (kinetic : X → ℝ) := by unfold kinetic; fun_prop
    apply (integrable_indicator_iff (isOpen_lt k (continuous_const (y:=E))).measurableSet).mpr
    apply (c.continuousOn.integrableOn_compact (isCompact_closedBall (0:X) (|E|+1))).mono_set
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖x‖^2/2 < E at hx
    nlinarith [le_abs_self E,sq_nonneg (‖x‖-1)]
  rw [polar_integral i]
  apply integral_nonpos
  intro r
  have hr : 0 < (r:ℝ) := r.property
  have eq (u : Metric.sphere (0:X) 1) :
      (r:ℝ) • (u:X) ∈ S ↔ (r:ℝ)^2/2 < E := by
    simp [S,kinetic,norm_smul,abs_of_pos hr]
  by_cases he : (r:ℝ)^2/2 < E
  · unfold angular
    simp_rw [indicator_of_mem ((eq _).mpr he)]
    exact h _ hr
  unfold angular
  simp_rw [indicator_of_notMem (mt (eq _).mp he)]
  simp

theorem angular_ellipsoid [Nontrivial X] {f Q : X → ℝ} (c : Continuous f)
    (L : X ≃L[ℝ] X) (q : ∀ x, Q (L x) = kinetic x)
    (h : ∀ r : ℝ, 0 < r → angular (f ∘ L) r ≤ 0) (E : ℝ) :
    (∫ x, {x | Q x < E}.indicator f x) ≤ 0 := by
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure X)
    MeasurableSet.univ (fun x _ => (L.hasFDerivAt (x:=x)).hasFDerivWithinAt)
    L.injective.injOn ({x | Q x < E}.indicator f)
  have a (x : X) : {x | Q x < E}.indicator f (L x) =
      {x | kinetic x < E}.indicator (f ∘ L) x := by
    simp [Set.indicator,q]
  rw [image_univ,L.surjective.range_eq, setIntegral_univ,setIntegral_univ] at eq
  simp_rw [a,smul_eq_mul] at eq
  rw [eq,integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (angular_ball (c.comp L.continuous) h E)

assert_kernel_only angular_ball
assert_kernel_only angular_ellipsoid



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
