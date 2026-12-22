import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeMomentum
import TetraStereo.Engine.RingRotorRefVolumeRay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A common compact bound for all rescaled energy deficits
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

def scaled (V : X → ℝ) (s : ℝ) (x : X) := V (s • x) / s^2

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Bound.scaled_bound (b : Bound V τ) {s : ℝ} (hs : 0 < s) :
    Bound (scaled V s) τ := by
  intro x
  rw [scaled,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have e := b (s • x)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at e
  linarith

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Bound.gap_majorant (b : Bound V τ) (ht : 0 < τ) (hE : 0 < E) (z : X × X) :
    ‖gap V E z‖ ≤
    (Metric.closedBall (0 : X × X) ((τ^2+2)*|E|+1)).indicator (fun _ => E) z := by
  by_cases k : z ∈ Metric.closedBall (0 : X × X) ((τ^2+2)*|E|+1)
  · rw [indicator_of_mem k,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),gap]
    exact max_le (sub_le_self _ (b.H_nonneg ht z)) hE.le
  have h : z ∉ shell V E := by
    intro hz
    apply k
    rw [Metric.mem_closedBall,dist_zero_right]
    exact b.radius ht hz
  rw [indicator_of_notMem k,gap_eq,indicator_of_notMem h,norm_zero]

theorem J_limit (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (hE : 0 < E) :
    Tendsto (fun s => J (scaled V s) E) (𝓝[>] 0) (𝓝 (J (quadratic F) E)) := by
  have b : Bound V τ := fun x => coercive hc hf hw v0 he ht x
  have hz := Period.odd_force hc hf he 0
  rw [neg_zero] at hz
  haveI : IsAddTorsionFree X := .of_isTorsionFree ℝ _
  have f0 : F 0 = 0 := neg_eq_self.mp hz.symm
  let K := Metric.closedBall (0 : X × X) ((τ^2+2)*|E|+1)
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator (fun _ => E)) ?_ ?_ ?_ ?_
  · filter_upwards with s
    have c : Continuous (scaled V s) :=
      (hw.diff.continuous.comp (continuous_const.smul continuous_id')).div_const _
    exact (gap_cont c E).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall ((b.scaled_bound hs).gap_majorant ht hE)
  · apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  filter_upwards with z
  exact (tendsto_const_nhds.sub
    (tendsto_const_nhds.add (potential_blowup hf hw v0 f0 z.1))).max tendsto_const_nhds

assert_kernel_only scaled
assert_kernel_only Bound.scaled_bound
assert_kernel_only Bound.gap_majorant
assert_kernel_only J_limit



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
