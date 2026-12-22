import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphPencil
import Mathlib.MeasureTheory.Integral.Marginal

/-! # Null exceptional sets for arbitrary independent atomless stiffnesses -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

namespace Generic
variable {d v x y : X} {K : X →ₗ[ℝ] X} {ρ a t : ℝ}

open MeasureTheory
open scoped ENNReal

theorem projection {E : Type} [TopologicalSpace E] [SigmaCompactSpace E]
    (R : (ι → ℝ) → E → Prop) (hc : IsClosed {z : (ι → ℝ) × E | R z.1 z.2}) :
    MeasurableSet {k | ∃ x, R k x} := by
  have hs := isSigmaCompact_univ.of_isClosed_subset hc (subset_univ _)
  obtain ⟨K,hk,he⟩ := hs.image continuous_fst
  have eq : {k | ∃ x, R k x} = Prod.fst '' {z : (ι → ℝ) × E | R z.1 z.2} := by
    ext k
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(k,x),hx,rfl⟩
    · rintro ⟨⟨k,x⟩,hx,rfl⟩
      exact ⟨x,hx⟩
  rw [eq,← he]
  exact MeasurableSet.iUnion fun n => (hk n).measurableSet

theorem fubini [DecidableEq ι] (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (i : ι) [NoAtoms (μ i)] {s : Set (ι → ℝ)} (hm : MeasurableSet s)
    (hf : ∀ k, {t | Function.update k i t ∈ s}.Finite) :
    ∀ᵐ k ∂Measure.pi μ, k ∉ s := by
  let f := s.indicator (1 : (ι → ℝ) → ℝ≥0∞)
  have mf : Measurable f := measurable_one.indicator hm
  have h : (fun k => ∫⁻ t, f (Function.update k i t) ∂μ i) = (0 : (ι → ℝ) → ℝ≥0∞) := by
    funext k
    change (∫⁻ t, f (Function.update k i t) ∂μ i) = 0
    apply Eq.trans _ (lintegral_zero (μ := μ i))
    apply lintegral_congr_ae
    apply ae_iff.mpr
    apply measure_mono_null _ ((hf k).measure_zero _)
    intro t ht
    by_contra hn
    change Function.update k i t ∉ s at hn
    exact ht (Set.indicator_of_notMem hn _)
  have e : Measure.pi μ s = 0 := by
    rw [← lintegral_indicator_one hm,lintegral_eq_lmarginal_univ (0 : ι → ℝ),
      lmarginal_erase' f mf (Finset.mem_univ i),h]
    simp [lmarginal]
  simpa only [ae_iff,not_not,setOf_mem_eq] using e

assert_kernel_only projection
assert_kernel_only fubini
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
