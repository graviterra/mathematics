import TetraStereo.Gaussian.Tail
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Median errors by reflection across the diagonal

Use coordinates (M, −D). When these have the same atomless law and are
independent, each square splits into two triangles of equal mass. This avoids
conditioning and does not require simultaneous realizations for three scores.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Gaussian.Quantile

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]

/-- Atomlessness makes every interior upper-tail mass attainable. -/
theorem exists_cut {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ a : ℝ, μ.real (Ici a) = p := by
  have hleft : Tendsto (fun x => μ.real (Ici x)) atBot (𝓝 1) := by
    simpa only [Measure.real, Function.comp_def, measure_univ, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Ici_atBot μ)
  have hright : Tendsto (fun x => μ.real (Iic x)) atTop (𝓝 1) := by
    simpa only [Measure.real, Function.comp_def, measure_univ, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Iic_atTop μ)
  obtain ⟨a, ha⟩ := (hleft.eventually (lt_mem_nhds hp')).exists
  obtain ⟨b, hab, hb⟩ := ((eventually_ge_atTop a).and
    (hright.eventually (lt_mem_nhds (show 1 - p < 1 by linarith)))).exists
  have hb' : μ.real (Ici b) ≤ p := by
    rw [← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    change 1 - p < μ.real (Iic b) at hb
    linarith
  have hcont : ContinuousOn (fun x => μ.real (Ici x)) (Icc a b) := by
    have hi := intervalIntegral.continuousOn_primitive
      (f := fun _ : ℝ => (1 : ℝ)) (μ := μ) (a := a) (b := b)
      (integrable_const _).integrableOn
    refine ((continuousOn_const (c := μ.real (Ioi a))).sub hi).congr ?_
    intro x hx
    simp only [setIntegral_const, smul_eq_mul, mul_one]
    rw [← measureReal_congr Ioi_ae_eq_Ici, ← Ioi_diff_Ioi,
      measureReal_diff (Ioi_subset_Ioi hx.1) measurableSet_Ioi]
    ring
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hab hcont (show p ∈ _ from ⟨hb', ha.le⟩)
  exact ⟨x, hx⟩

/-- The diagonal has zero product mass. Reflection swaps the two closed
triangles, so either choice of boundary gives half the mass of the square. -/
theorem triangles {s : Set ℝ} (hs : MeasurableSet s) :
    (μ.prod μ).real {z : ℝ × ℝ | z ∈ s ×ˢ s ∧ z.2 ≤ z.1} = (μ.real s)^2 / 2 ∧
    (μ.prod μ).real {z : ℝ × ℝ | z ∈ s ×ˢ s ∧ z.1 < z.2} = (μ.real s)^2 / 2 := by
  let A := {z : ℝ × ℝ | z ∈ s ×ˢ s ∧ z.2 ≤ z.1}
  let B := Prod.swap ⁻¹' A
  let C := {z : ℝ × ℝ | z ∈ s ×ˢ s ∧ z.1 < z.2}
  have hA : MeasurableSet A := (hs.prod hs).inter (measurableSet_le measurable_snd measurable_fst)
  have hB : MeasurableSet B := measurable_swap hA
  have hAB : (μ.prod μ).real B = (μ.prod μ).real A := by
    unfold B Measure.real
    rw [← Measure.map_apply measurable_swap hA, Measure.prod_swap]
  have hab : A ∪ B = s ×ˢ s := by
    ext z
    constructor
    · rintro (h | h)
      · exact h.1
      · exact ⟨h.1.2, h.1.1⟩
    · intro hz
      rcases le_total z.2 z.1 with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨⟨hz.2, hz.1⟩, h⟩
  have hnull : AEDisjoint (μ.prod μ) A B := by
    apply Measure.measure_prod_null_of_ae_null (hA.inter hB)
    refine Eventually.of_forall fun x => measure_mono_null ?_ (measure_singleton x)
    intro y hy
    exact le_antisymm hy.1.2 hy.2.2
  have hsum := measureReal_union₀ hB.nullMeasurableSet hnull
  rw [hab, measureReal_prod_prod, hAB] at hsum
  have hac : A ∪ C = s ×ˢ s := by
    ext z
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hz
      rcases le_or_gt z.2 z.1 with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  have hd : Disjoint A C := disjoint_left.mpr fun _ ha hc => not_lt.mpr ha.2 hc.2
  have hsum' := measureReal_union' (μ := μ.prod μ) hd hA
  rw [hac, measureReal_prod_prod] at hsum'
  change (μ.prod μ).real A = _ ∧ (μ.prod μ).real C = _
  constructor <;> linarith

/-- For the score X = M + D, these are P(X ≥ 0, M < a) and P(M ≥ a, X < 0). -/
theorem errors (a : ℝ) :
    (μ.prod μ).real {z : ℝ × ℝ | 0 ≤ z.1 - z.2 ∧ z.1 < a} = (1 - μ.real (Ici a))^2 / 2 ∧
    (μ.prod μ).real {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 - z.2 < 0} = (μ.real (Ici a))^2 / 2 := by
  have h₁ : {z : ℝ × ℝ | 0 ≤ z.1 - z.2 ∧ z.1 < a} =
      {z : ℝ × ℝ | z ∈ Iio a ×ˢ Iio a ∧ z.2 ≤ z.1} := by
    ext z
    simp only [mem_setOf_eq, mem_prod, mem_Iio, sub_nonneg]
    exact ⟨fun ⟨h, ha⟩ => ⟨⟨ha, h.trans_lt ha⟩, h⟩, fun h => ⟨h.2, h.1.1⟩⟩
  have h₂ : {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 - z.2 < 0} =
      {z : ℝ × ℝ | z ∈ Ici a ×ˢ Ici a ∧ z.1 < z.2} := by
    ext z
    simp only [mem_setOf_eq, mem_prod, mem_Ici, sub_neg]
    exact ⟨fun ⟨ha, h⟩ => ⟨⟨ha, ha.trans h.le⟩, h⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [h₁, h₂, (triangles μ measurableSet_Iio).1, (triangles μ measurableSet_Ici).2,
    ← probReal_compl_eq_one_sub (μ := μ) measurableSet_Ici, compl_Ici]
  exact ⟨rfl, rfl⟩

/-- The two quantiles in the Gaussian pair comparison of Section 3.1. -/
theorem median {h k : ℝ} (tails : ∀ a, μ.real (Ici a) = Tail.common a)
    (hh : Tail.common h = 2/3) (hk : Tail.common k = 1/3) :
    (μ.prod μ).real {z : ℝ × ℝ | 0 ≤ z.1 - z.2 ∧ z.1 < h} = 1/18 ∧
    (μ.prod μ).real {z : ℝ × ℝ | k ≤ z.1 ∧ z.1 - z.2 < 0} = 1/18 := by
  rw [(errors μ h).1, (errors μ k).2, tails, tails, hh, hk]
  norm_num

#print axioms exists_cut
#print axioms triangles
#print axioms errors
#print axioms median
end Gaussian.Quantile
