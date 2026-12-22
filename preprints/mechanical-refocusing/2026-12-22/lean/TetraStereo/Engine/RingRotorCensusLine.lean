import TetraStereo.KernelOnly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.DiscreteSubset

/-!
# Countability along a line without continuity of the competing gradient

Suppose the exceptional times are isolated at each point of a line.
A differentiable scalar function whose derivative exceeds a threshold
in norm only at exceptional points must satisfy the same bound on
its secant slope for all but countably many times. The function and
threshold can both vary with the time.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter MeasureTheory
open scoped Topology

theorem countable_positive {w : ℝ → ℝ} (hw : ∀ t, Tendsto w (𝓝[≠] t) (𝓝 0)) :
    {t | 0 < w t}.Countable := by
  let D (q : ℚ) := {t | 0 < (q:ℝ) ∧ (q:ℝ) < w t}
  have hd (q : ℚ) : (D q).Countable := by
    have hc : IsClosed (D q) ∧ IsDiscrete (D q) := by
      refine isClosed_and_discrete_iff.mpr fun t => disjoint_principal_right.mpr ?_
      by_cases hq : 0 < (q:ℝ)
      · filter_upwards [(hw t).eventually (gt_mem_nhds hq)] with s hs
        exact fun h => hs.not_gt h.2
      · exact Eventually.of_forall fun _ h => hq h.1
    exact hc.1.isLindelof.countable_of_isDiscrete hc.2
  refine (countable_iUnion hd).mono fun t ht => ?_
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (show 0 < w t from ht)
  exact mem_iUnion.mpr ⟨q,hq,hqt⟩

/-- A secant exceeding a threshold forces a positive measure set of
derivatives exceeding it. Integrability in this argument follows from
the putative almost everywhere bound. -/
theorem active_measure {g : ℝ → ℝ} {C : ℝ} (hd : Differentiable ℝ g)
    (he : C < ‖g 1 - g 0‖) :
    0 < (volume.restrict (Ioc (0:ℝ) 1)).real {s | C < ‖deriv g s‖} := by
  apply lt_of_le_of_ne measureReal_nonneg
  intro hz
  have ha : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), ‖deriv g s‖ ≤ C := by
    rw [ae_iff]
    simp only [not_le]
    exact (measureReal_eq_zero_iff (by finiteness)).mp hz.symm
  have hi : IntervalIntegrable (deriv g) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrable_const C).mono' (measurable_deriv g).aestronglyMeasurable ha)
  have h := intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) hi
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  have hh := norm_setIntegral_le_of_norm_le_const_ae (by simp) ha
  rw [h] at hh
  exact he.not_ge (by simpa using hh)

/-- A relation in space and time. Only the time sections must be isolated.
No measurability of the relation or of any choice of witnesses in time
is required. -/
def lineTimes (P : ℝ → ℝ → Prop) :=
  {t : ℝ | ∃ (g : ℝ → ℝ) (C : ℝ), Differentiable ℝ g ∧ C < ‖g 1 - g 0‖ ∧
    ∀ s ∈ Ioc (0:ℝ) 1, C < ‖deriv g s‖ → P s t}

theorem countable_line {P : ℝ → ℝ → Prop}
    (hp : ∀ s ∈ Ioc (0:ℝ) 1, ∀ t, ∀ᶠ r in 𝓝[≠] t, ¬P s r) :
    (lineTimes P).Countable := by
  classical
  have hc (r : ℝ) : ∃ (g : ℝ → ℝ) (C : ℝ),
      (r ∈ lineTimes P → Differentiable ℝ g ∧ C < ‖g 1 - g 0‖) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, C < ‖deriv g s‖ → P s r := by
    by_cases hr : r ∈ lineTimes P
    · obtain ⟨g,C,hg,he,hh⟩ := hr
      exact ⟨g,C,fun _ => ⟨hg,he⟩,hh⟩
    · exact ⟨fun _ => 0,0,fun a => (hr a).elim,by simp⟩
  choose g C hg hs using hc
  let D := fun r => {s | C r < ‖deriv (g r) s‖}
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hm (r : ℝ) : MeasurableSet (D r) :=
    measurableSet_lt measurable_const (measurable_deriv (g r)).norm
  have hlim (t : ℝ) : Tendsto (fun r => μ.real (D r)) (𝓝[≠] t) (𝓝 0) := by
    let f := fun r => (D r).indicator (1 : ℝ → ℝ)
    have hn : ∀ r, AEStronglyMeasurable (f r) μ :=
      fun r => (measurable_one.indicator (hm r)).aestronglyMeasurable
    have hb (r s : ℝ) : ‖f r s‖ ≤ 1 := by
      by_cases h : s ∈ D r <;> simp [f,h]
    have hl : ∀ᵐ s ∂μ, Tendsto (fun r => f r s) (𝓝[≠] t) (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp s h t] with r hr
      exact (indicator_of_notMem (show s ∉ D r from fun ha => hr (hs r s h ha)) _).symm
    have he := tendsto_integral_filter_of_norm_le_const (μ := μ) (F := f)
      (f := fun _ => (0:ℝ)) (Eventually.of_forall hn)
      ⟨1,Eventually.of_forall fun r => ae_of_all μ (hb r)⟩ hl
    simpa only [f,integral_indicator_one (hm _),integral_zero] using he
  exact (countable_positive hlim).mono fun t ht =>
    active_measure (hg t ht).1 (hg t ht).2

assert_kernel_only countable_positive
assert_kernel_only active_measure
assert_kernel_only countable_line

end TetraStereo.Engine.RingSaddle.Passage.Census
end
