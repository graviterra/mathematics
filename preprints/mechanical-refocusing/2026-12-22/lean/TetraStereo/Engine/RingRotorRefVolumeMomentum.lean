import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeGap

/-!
# Momentum dilation and Haar scaling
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

def dilate (s : ℝ) (z : X × X) := (z.1,s • z.2)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem dilate_cont (s : ℝ) : Continuous (dilate s : X × X → X × X) := by
  unfold dilate
  fun_prop

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [InnerProductSpace ℝ X] in
theorem gap_support (V : X → ℝ) (E : ℝ) : Function.support (gap V E) ⊆ shell V E := by
  rw [gap_eq]
  exact Set.support_indicator_subset

theorem Bound.dilate_integrable (b : Bound V τ) (ht : 0 < τ) (c : Continuous V)
    (E : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z => gap V E (dilate s z)) := by
  have k := Metric.isCompact_of_isClosed_isBounded isClosed_closure (b.bounded ht E).closure
  apply ((gap_cont c E).comp (dilate_cont s)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (k.image (dilate_cont s⁻¹))
  intro z hz
  exact ⟨dilate s z,subset_closure (gap_support _ _ hz),by
    simp [dilate,inv_smul_smul₀ hs.ne']⟩

theorem Bound.dilate_integral (b : Bound V τ) (ht : 0 < τ) (c : Continuous V)
    (E : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ z, gap V E (dilate s z)) = (s^(Module.finrank ℝ X))⁻¹ * J V E := by
  have a : Integrable (fun z => gap V E (dilate s z)) (volume.prod volume) :=
    b.dilate_integrable ht c E hs
  have d : Integrable (gap V E) (volume.prod volume) := b.gap_integrable ht c E
  change (∫ z, gap V E (dilate s z) ∂volume.prod volume) = _ * ∫ z, gap V E z ∂volume.prod volume
  rw [integral_prod _ a,integral_prod _ d,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  exact Measure.integral_comp_smul_of_nonneg volume (fun y => gap V E (x,y)) s (hR := hs.le)

assert_kernel_only dilate
assert_kernel_only dilate_cont
assert_kernel_only gap_support
assert_kernel_only Bound.dilate_integrable
assert_kernel_only Bound.dilate_integral



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
