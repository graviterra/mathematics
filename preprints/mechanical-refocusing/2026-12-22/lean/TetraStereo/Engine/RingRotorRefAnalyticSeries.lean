import TetraStereo.KernelOnly
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Lifting analytic functions to a space of continuous paths

At a constant path, each power-series coefficient acts pointwise. Its
operator norm does not increase, so the original radius still works in
the supremum norm.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.AnalyticFlow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Type) [TopologicalSpace I] [CompactSpace I]

def coefficient {n : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    MultilinearMap ℝ (fun _ : Fin n => C(I,E)) C(I,F) where
  toFun m := ⟨fun t => P (fun i => m i t),
    P.cont.comp (continuous_pi fun i => (m i).continuous)⟩
  map_update_add' m i x y := ContinuousMap.ext fun t =>
    (P.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_add m i x y
  map_update_smul' m i c x := ContinuousMap.ext fun t =>
    (P.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_smul m i c x

theorem coefficient_bound {n : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (m : Fin n → C(I,E)) : ‖coefficient I P m‖ ≤ ‖P‖ * ∏ i, ‖m i‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  exact P.le_opNorm_mul_prod_of_le fun i => (m i).norm_coe_le_norm t

def liftSeries (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(I,E) C(I,F) :=
  fun n => (coefficient I (p n)).mkContinuous ‖p n‖ (coefficient_bound I (p n))

theorem radius (p : FormalMultilinearSeries ℝ E F) :
    p.radius ≤ (liftSeries I p).radius :=
  FormalMultilinearSeries.radius_le_of_le fun n =>
    (coefficient I (p n)).mkContinuous_norm_le (norm_nonneg _) (coefficient_bound I (p n))

theorem superposition [CompleteSpace F] (f : C(E,F)) {x : E} (ha : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun γ : C(I,E) => f.comp γ) (ContinuousMap.const I x) := by
  obtain ⟨p,r,hp⟩ := ha
  have hr := hp.r_le.trans (radius I p)
  refine ⟨liftSeries I p,r,hr,hp.r_pos,?_⟩
  intro γ hγ
  have h := (liftSeries I p).hasSum (Metric.eball_subset_eball hr hγ)
  convert h using 1
  apply ContinuousMap.ext
  intro t
  have he : γ t ∈ Metric.eball 0 r := by
    rw [mem_eball_zero_iff] at hγ ⊢
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖γ t‖₊ ≤ ‖γ‖₊ from
      γ.norm_coe_le_norm t)) hγ
  exact (hp.hasSum he).unique ((ContinuousMap.evalCLM ℝ t).hasSum h)

assert_kernel_only coefficient_bound
assert_kernel_only radius
assert_kernel_only superposition

end TetraStereo.Engine.RingSaddle.Passage.AnalyticFlow
end
