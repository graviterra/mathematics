import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeDefs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Invariant averages on a bounded Hamiltonian sublevel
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

theorem Bound.integrable (b : Bound V τ) (ht : 0 < τ) (E : ℝ)
    {g : X × X → ℝ} (cg : Continuous g) : IntegrableOn g (shell V E) := by
  have c := Metric.isCompact_of_isClosed_isBounded isClosed_closure (b.bounded ht E).closure
  exact (cg.continuousOn.integrableOn_compact c).mono_set subset_closure

theorem mean (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (b : Bound V τ) (ht : 0 < τ) (E : ℝ) {g : X × X → ℝ} (cg : Continuous g) :
    (∫ z in shell V E, ∫ t in (0:ℝ)..τ, g (hc.flow z t)) = τ * ∫ z in shell V E, g z := by
  have inv (t : ℝ) :
      (∫ z in shell V E, g (hc.flow z t)) = ∫ z in shell V E, g z := by
    have m := hc.preserves hf hw E t
    simpa only [m.map_eq,Complete.atTime] using
      (integral_map (μ := volume.restrict (shell V E)) m.measurable.aemeasurable
        cg.aestronglyMeasurable).symm
  let f := fun t z => g (hc.flow z t)
  have cf : Continuous (Function.uncurry f) := cg.comp (hc.continuous hf)
  have k : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc 0 τ)).prod (volume.restrict (shell V E))) := by
    rw [Measure.prod_restrict,uIoc_of_le ht.le]
    have c := Metric.isCompact_of_isClosed_isBounded isClosed_closure (b.bounded ht E).closure
    exact (cf.continuousOn.integrableOn_compact (isCompact_Icc.prod c)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_closure)
  rw [← intervalIntegral_integral_swap k]
  simp only [f,inv,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem mean_kinetic (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) {E : ℝ}
    (_hE : 0 < E) :
    (∫ z in shell V E, ‖z.2‖^2) = ∫ z in shell V E, H V z := by
  have e := mean hc hf hw (fun x => coercive hc hf hw v0 he ht x) ht E
    (g := fun z => ‖z.2‖^2) (by fun_prop)
  simp only [kinetic_identity hc hf hw v0 he,integral_const_mul] at e
  exact mul_left_cancel₀ ht.ne' e.symm

assert_kernel_only Bound.integrable
assert_kernel_only mean
assert_kernel_only mean_kinetic



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
