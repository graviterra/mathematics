import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeGap
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Integrals of angular means in finite dimensions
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

/-- The integral on a radius using the rotation-invariant sphere measure. -/
def angular (f : X → ℝ) (r : ℝ) :=
  ∫ u : Metric.sphere (0 : X) 1, f (r • (u : X)) ∂(volume : Measure X).toSphere

theorem angular_continuous {f : X → ℝ} (c : Continuous f) : Continuous (angular f) := by
  have a : Continuous (Function.uncurry (fun (r : ℝ) (u : Metric.sphere (0 : X) 1) =>
      f (r • (u : X)))) := by unfold Function.uncurry; fun_prop
  simpa [angular] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure X).toSphere) a isCompact_univ

theorem polar_integral [Nontrivial X] {f : X → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ r : Ioi (0 : ℝ), angular f r ∂Measure.volumeIoiPow
      (Module.finrank ℝ X - 1) := by
  let g := f ∘ Subtype.val ∘ (homeomorphUnitSphereProd X).symm
  let p := (volume : Measure X).measurePreserving_homeomorphUnitSphereProd
  have i : Integrable g ((volume : Measure X).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ X - 1))) := by
    rw [← p.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have j := (integrableOn_iff_comap_subtypeVal (μ := volume)
      (measurableSet_singleton (0:X)).compl).mp (h.integrableOn)
    simpa only [g,Function.comp_def,Homeomorph.symm_apply_apply] using j
  rw [← show (∫ x, g (homeomorphUnitSphereProd X x) ∂(volume : Measure X).comap (↑)) =
      ∫ x, f x from by
    simp only [g,Function.comp_apply,Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton],
    p.integral_comp (Homeomorph.measurableEmbedding _) g,integral_prod_symm _ i]
  simp only [g,Function.comp_apply,homeomorphUnitSphereProd_symm_apply_coe,angular]

theorem polar_average [Nontrivial X] {f : X → ℝ} (h : Integrable f) :
    (∫ x : X, angular f ‖x‖) = (volume : Measure X).toSphere.real univ * ∫ x, f x := by
  rw [polar_integral h,← smul_eq_mul,← integral_fun_snd]
  rw [← restrict_compl_singleton (μ := (volume : Measure X)) 0,
    ← integral_subtype_comap (measurableSet_singleton _).compl (fun x => angular f ‖x‖)]
  simpa using (volume : Measure X).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) (angular f ∘ Subtype.val ∘ Prod.snd)

assert_kernel_only angular
assert_kernel_only angular_continuous
assert_kernel_only polar_integral
assert_kernel_only polar_average



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
