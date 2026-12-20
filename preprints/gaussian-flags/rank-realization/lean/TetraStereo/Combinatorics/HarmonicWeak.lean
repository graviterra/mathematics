import TetraStereo.Combinatorics.HarmonicChar
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Tactic.FieldSimp

/-!
# Weak convergence from the characteristic estimates

Obtain tightness uniformly over all unit weight lists, then identify each
cluster point. No independence or symmetry assumptions are imposed on atoms
of the initial scalar law. Independent copies use the exact product measure.
-/
noncomputable section
namespace Graviterra.Harmonic
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

/-- Uniform control of the characteristic functions near zero prevents
probability mass from escaping. -/
theorem tightAtZero {ν : ℕ → ProbabilityMeasure ℝ}
    (zero : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n t, |t| < δ →
      ‖1 - charFun (ν n : Measure ℝ) t‖ ≤ ε) :
    IsTightMeasureSet {((p : ProbabilityMeasure ℝ) : Measure ℝ) | p ∈ range ν} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε he => ?_
  by_cases top : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => top ▸ le_top⟩
  have pos := ENNReal.toReal_pos he.ne' top
  obtain ⟨δ, hd, small⟩ := zero (ε.toReal/2) (by positivity)
  let r : ℝ := 4 / δ
  have hr : 0 < r := by unfold r; positivity
  have scale : 2 * r⁻¹ = δ/2 := by unfold r; field_simp; ring
  have neg : -2 * r⁻¹ = -(δ/2) := by rw [neg_mul, scale]
  refine ⟨Icc (-r) r, isCompact_Icc, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) top).mp
  have sub : (Icc (-r) r)ᶜ ⊆ {x : ℝ | r < |x|} := by
    intro x hx
    exact lt_of_not_ge fun h => hx (abs_le.mp h)
  refine le_trans (measureReal_mono (μ := (ν n : Measure ℝ)) sub)
    ((measureReal_abs_gt_le_integral_charFun hr).trans ?_)
  rw [neg, scale]
  have hbound : ‖∫ t in -(δ/2)..(δ/2), 1 - charFun (ν n : Measure ℝ) t‖ ≤
      ε.toReal/2 * |δ/2 - -(δ/2)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by linarith : -(δ/2) ≤ δ/2)] at ht
    exact small n t (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2⁻¹*r)).trans ?_
  rw [abs_of_pos (by linarith : 0 < δ/2 - -(δ/2))]
  unfold r
  apply le_of_eq
  field_simp
  ring

/-- Tightness plus convergence of every characteristic value imply weak convergence. -/
theorem weakOfChar {ν : ℕ → ProbabilityMeasure ℝ} {π : ProbabilityMeasure ℝ}
    (tight : IsTightMeasureSet {((p : ProbabilityMeasure ℝ) : Measure ℝ) | p ∈ range ν})
    (lim : ∀ t, Tendsto (fun n => charFun (ν n : Measure ℝ) t) atTop
      (𝓝 (charFun (π : Measure ℝ) t))) : Tendsto ν atTop (𝓝 π) := by
  have compact := isCompact_closure_of_isTightMeasureSet tight
  refine compact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n)) ?_
  intro p _ hp
  apply Subtype.ext
  change (p : Measure ℝ) = (π : Measure ℝ)
  apply Measure.ext_of_charFun
  ext t
  haveI : (𝓝 p ⊓ map ν atTop).NeBot := hp
  have first : Tendsto (fun q : ProbabilityMeasure ℝ => charFun (q : Measure ℝ) t)
      (𝓝 p) (𝓝 (charFun (p : Measure ℝ) t)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (tendsto_id : Tendsto id (𝓝 p) (𝓝 p)) (BoundedContinuousFunction.innerProbChar t)
  have second : Tendsto (fun q : ProbabilityMeasure ℝ => charFun (q : Measure ℝ) t)
      (map ν atTop) (𝓝 (charFun (π : Measure ℝ) t)) := tendsto_map'_iff.mpr (lim t)
  exact tendsto_nhds_unique (first.mono_left inf_le_left) (second.mono_left inf_le_right)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ≥0}
  {α : ℕ → Type} [∀ n, Fintype (α n)]

/-- Uniform tightness needs only the moment condition and unit normalization. -/
theorem tightRows (h : Moments μ v) (w : ∀ n, α n → ℝ)
    (unit : ∀ n, ∑ i, (w n i)^2 = 1) :
    IsTightMeasureSet {((p : ProbabilityMeasure ℝ) : Measure ℝ) |
      p ∈ range (fun n => row μ (w n))} := by
  apply tightAtZero
  intro ε he
  obtain ⟨δ, hp, b⟩ := rowError h zero_lt_one
  have g : Continuous (charFun (gaussianReal 0 v)) := by
    rw [show charFun (gaussianReal 0 v) = fun t : ℝ =>
      Complex.exp (t * (0:ℂ) * Complex.I - v * (t:ℂ)^2 / 2) by
        ext t; simpa using charFun_gaussianReal (μ := 0) (v := v) t]
    fun_prop
  have l : Tendsto (fun t : ℝ => ‖1 - charFun (gaussianReal 0 v) t‖ + 1 * t^2)
      (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => ‖1 - charFun (gaussianReal 0 v) t‖ + 1 * t^2) := by
      fun_prop
    simpa using c.tendsto 0
  obtain ⟨η, hη, le⟩ := Metric.eventually_nhds_iff.mp (l.eventually (gt_mem_nhds he))
  refine ⟨min η δ, lt_min hη hp, fun n t ht => ?_⟩
  obtain ⟨e, d⟩ := lt_min_iff.mp ht
  have small (i : α n) : |w n i * t| < δ := by
    have a : (w n i)^2 ≤ 1 := by
      exact le_trans (Finset.single_le_sum (f := fun j => (w n j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)) (unit n).le
    have l : |w n i| ≤ 1 := by nlinarith [sq_abs (w n i)]
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) l) d
  have approx := b _ _ (unit n) t small
  rw [norm_sub_rev] at approx
  refine (norm_sub_le_norm_sub_add_norm_sub _ (charFun (gaussianReal 0 v) t) _).trans
    ((add_le_add le_rfl approx).trans ?_)
  exact le_of_lt (le (by simpa only [Real.dist_eq, sub_zero] using e))

def normal (v : ℝ≥0) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩

/-- The weighted triangular array central limit theorem for independent copies.
The law of each row uses no approximation of the independence relation. -/
theorem centralLimit (h : Moments μ v) (w : ∀ n, α n → ℝ)
    (unit : ∀ n, ∑ i, (w n i)^2 = 1)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i, |w n i| < δ) :
    Tendsto (fun n => row μ (w n)) atTop (𝓝 (normal v)) :=
  weakOfChar (tightRows h w unit) (infinitesimal h w unit small)

end Graviterra.Harmonic
#print axioms Graviterra.Harmonic.tightAtZero
#print axioms Graviterra.Harmonic.weakOfChar
#print axioms Graviterra.Harmonic.tightRows
#print axioms Graviterra.Harmonic.centralLimit
