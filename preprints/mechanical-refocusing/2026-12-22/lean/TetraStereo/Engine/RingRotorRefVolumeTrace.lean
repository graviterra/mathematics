import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeRestore
import TetraStereo.Engine.RingRotorRefVolumeAngular
import TetraStereo.Engine.RingRotorRefVolumeGreen

/-!
# A trace test for the ellipsoid discrepancy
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

/-- The curvature test compares the Hessian at each position with the one at rest. -/
def curvature_test (F : X → X) : Prop :=
  ∀ x, LinearMap.trace ℝ X
    (((curvatureMap F 0).inverse.comp (curvatureMap F x)).toLinearMap) ≤ Module.finrank ℝ X

omit [MeasurableSpace X] [BorelSpace X] in
theorem excess_trace (hf : ContDiff ℝ 1 F) (L : X →L[ℝ] X)
    (e : (curvatureMap F 0).inverse = L.comp L.adjoint) (tr : curvature_test F) (x : X) :
    LinearMap.trace ℝ X (fderiv ℝ (excessGradient L F) x).toLinearMap ≤ 0 := by
  have k := ((hf.differentiable one_ne_zero (L x)).hasFDerivAt.comp x L.hasFDerivAt).neg
  have j := (L.adjoint.hasFDerivAt.comp x k).sub (hasFDerivAt_id x)
  have de : fderiv ℝ (excessGradient L F) x =
      (L.adjoint.comp (curvatureMap F (L x))).comp L - ContinuousLinearMap.id ℝ X := j.fderiv
  rw [de]
  change LinearMap.trace ℝ X
    ((L.adjoint.toLinearMap.comp (curvatureMap F (L x)).toLinearMap).comp
      L.toLinearMap - LinearMap.id) ≤ 0
  rw [map_sub,LinearMap.trace_id,sub_nonpos,LinearMap.trace_comp_cycle']
  have q := tr (L x)
  rw [e] at q
  exact q

theorem curvature_angular [Nontrivial X] (hf : ContDiff ℝ 1 F) (hw : Work F V) (v0 : V 0 = 0)
    (L : X →L[ℝ] X) (q : ∀ x, quadratic F (L x) = kinetic x)
    (e : (curvatureMap F 0).inverse = L.comp L.adjoint) (tr : curvature_test F)
    (r : ℝ) (hr : 0 < r) : angular ((V - quadratic F) ∘ L) r ≤ 0 := by
  refine angular_of_divergence ?_ (excess_gradient L hw q) ?_ (excess_trace hf L e tr) r hr
  · simp [v0,quadratic]
  exact (L.adjoint.contDiff.comp (hf.comp L.contDiff).neg).sub contDiff_id

/-- The global trace bound implies the signed discrepancy test at all levels. -/
theorem trace_criterion (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (tr : curvature_test F) (E : ℝ) :
    (∫ z in shell (quadratic F) E, V z.1 - quadratic F z.1) ≤ 0 := by
  obtain ⟨L,q,e⟩ := restoring_axes hc hf hw v0 he ht
  refine angular_criterion hc hf hw v0 he ht L q ?_ E
  cases subsingleton_or_nontrivial X with
  | inl t =>
    intro r _
    apply integral_nonpos
    intro u
    change V (L (r • (u:X))) - quadratic F (L (r • (u:X))) ≤ 0
    rw [t.elim (L _) 0]
    simp [v0,quadratic]
  | inr _ => exact curvature_angular hf hw v0 L.toContinuousLinearMap q e tr

assert_kernel_only curvature_test
assert_kernel_only excess_trace
assert_kernel_only curvature_angular
assert_kernel_only trace_criterion



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
