import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusMeasure

/-!
# Localizing the exceptional set

Even with infinite ambient measure a single countable exceptional set
works on every finite region preserved at the sampled time.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set MeasureTheory Real Filter

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {φ : Flow ℝ X} {μ : Measure X} {h : ℝ} {S : Set X} {f : X → ℝ}

omit [BorelSpace X] in
theorem fixed (hh : h ∉ exceptionalLp φ μ) (hf : MemLp f 1 μ)
    (he : f ∘ φ h =ᵐ[μ] f) (t : ℝ) : f ∘ φ t =ᵐ[μ] f :=
  by_contra fun hn => hh ⟨f,hf,he,t,hn⟩

omit [BorelSpace X] in
/-- A finite set invariant modulo null sets at a good time is invariant
modulo null sets at each time. -/
theorem fixed_set (hh : h ∉ exceptionalLp φ μ) (hs : MeasurableSet S)
    (hm : μ S ≠ ⊤) (he : φ h ⁻¹' S =ᵐ[μ] S) (t : ℝ) :
    φ t ⁻¹' S =ᵐ[μ] S := by
  have hb : (S.indicator fun _ => (1 : ℝ)) ∘ φ h =ᵐ[μ] S.indicator fun _ => 1 := by
    filter_upwards [he] with z hz
    have hi : φ h z ∈ S ↔ z ∈ S := iff_of_eq hz
    by_cases hj : z ∈ S
    · simp [hj,hi.mpr hj]
    · simp [hj,mt hi.mp hj]
  have ha := fixed hh (memLp_indicator_const 1 hs 1 (.inr hm)) hb t
  filter_upwards [ha] with z hz
  apply propext
  change φ t z ∈ S ↔ z ∈ S
  by_cases hi : φ t z ∈ S <;> by_cases hj : z ∈ S <;>
    simp [Function.comp_apply,hi,hj] at hz ⊢

/-- A real-valued continuous observable restricted to a finite region.
The region need only be invariant at h. Even this region can depend on h. -/
theorem fixed_restrict (hh : h ∉ exceptionalLp φ μ) (hs : MeasurableSet S)
    (hm : μ S ≠ ⊤) (hi : ∀ z, φ h z ∈ S ↔ z ∈ S)
    (hc : Continuous f) (he : EqOn (f ∘ φ h) f S) (t : ℝ) :
    EqOn (f ∘ φ t) f (μ.restrict S).support := by
  have h₀ : φ h ⁻¹' S =ᵐ[μ] S := ae_of_all μ fun z => propext (hi z)
  have ht := fixed_set hh hs hm h₀ t
  let g := S.indicator (arctan ∘ f)
  have hg : MemLp g 1 μ := by
    have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hm
    refine (memLp_indicator_iff_restrict hs).mpr ?_
    exact memLp_of_bounded (ae_of_all _ fun y => mem_Icc_of_Ioo (arctan_mem_Ioo (f y)))
      (continuous_arctan.comp hc).aestronglyMeasurable 1
  have hl : g ∘ φ h =ᵐ[μ] g := by
    refine ae_of_all μ fun z => ?_
    by_cases hz : z ∈ S
    · have hx : f (φ h z) = f z := he hz
      simp [g,hz,(hi z).mpr hz,hx]
    · simp [g,hz,mt (hi z).mp hz]
  have ha : f ∘ φ t =ᵐ[μ.restrict S] f := by
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae ht,
      ae_restrict_of_ae (fixed hh hg hl t)] with z hz ht' hf
    have hx : φ t z ∈ S := (iff_of_eq ht').mpr hz
    simpa [g,hz,hx] using hf
  have hk : Continuous (φ t) := φ.continuous continuous_const continuous_id
  exact fun _ hz => Measure.support_subset_of_isClosed (isClosed_eq (hc.comp hk) hc) ha hz

/-- Pointwise version on any open region in the support of the measure. -/
theorem fixed_open [μ.IsOpenPosMeasure] (hh : h ∉ exceptionalLp φ μ)
    (hs : IsOpen S) (hm : μ S ≠ ⊤) (hi : ∀ z, φ h z ∈ S ↔ z ∈ S)
    (hc : Continuous f) (he : EqOn (f ∘ φ h) f S) (t : ℝ) :
    EqOn (f ∘ φ t) f S := by
  intro z hz
  apply fixed_restrict hh hs.measurableSet hm hi hc he t
  exact Measure.interior_inter_support ⟨by rwa [hs.interior_eq],by
    rw [Measure.support_eq_univ]; trivial⟩

assert_kernel_only fixed
assert_kernel_only fixed_set
assert_kernel_only fixed_restrict
assert_kernel_only fixed_open

end TetraStereo.Engine.RingSaddle.Passage.Census
end
