import TetraStereo.Combinatorics.PassageTable

/-! Centered normal marginals at all closed cuts. The only exceptional
combination is a cut at zero and a limiting variance of zero. -/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section

lemma gaussian_scale (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt v * z) = gaussianReal 0 v := by
  have e := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
  rw [mul_zero,mul_one] at e
  exact e.trans (congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt v.coe_nonneg)))

lemma gaussian_hit (v : ℝ≥0) (t : ℝ) :
    (gaussianReal 0 v).real (Ici t) =
      ∫ z, {x : ℝ | t ≤ Real.sqrt v * x}.indicator (fun _ => (1:ℝ)) z ∂gaussianReal 0 1 := by
  rw [integral_indicator (measurableSet_le measurable_const (by fun_prop)),
    setIntegral_const,smul_eq_mul,mul_one,← gaussian_scale v,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem normal_tail {v : ℝ≥0} {w : ℕ → ℝ≥0}
    (c : Tendsto (fun i => (w i : ℝ)) atTop (𝓝 (v : ℝ))) (t : ℝ)
    (z : v = 0 → t = 0 → ∀ᶠ i in atTop, w i = 0) :
    Tendsto (fun i => (gaussianReal 0 (w i)).real (Ici t)) atTop
      (𝓝 ((gaussianReal 0 v).real (Ici t))) := by
  by_cases k : v = 0 ∧ t = 0
  · exact tendsto_const_nhds.congr' ((z k.1 k.2).mono fun i hi => by simp only [k.1,hi])
  have a : ∀ᵐ x ∂gaussianReal 0 1, Real.sqrt v * x ≠ t := by
    have hl : (gaussianReal 0 v) {t} = 0 := by
      by_cases u : v = 0
      · have ne : t ≠ 0 := fun e => k ⟨u,e⟩
        simp [u,gaussianReal_zero_var,Ne.symm ne]
      haveI := noAtoms_gaussianReal u (μ := 0)
      exact measure_singleton _
    rw [← gaussian_scale v,Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hl
    rw [ae_iff]
    simpa only [not_not] using hl
  simp_rw [gaussian_hit]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun i => (measurable_const.indicator (measurableSet_le measurable_const
      (by fun_prop))).aestronglyMeasurable
  · exact integrable_const _
  · intro i
    exact ae_of_all _ fun x => by simp only [indicator]; split <;> simp
  filter_upwards [a] with x hx
  have l := c.sqrt.mul_const x
  rcases lt_or_gt_of_ne hx with lo|hi
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.eventually (gt_mem_nhds lo)] with i e
    simp only [indicator,mem_setOf_eq,if_neg lo.not_ge,
      if_neg (not_le.mpr (show Real.sqrt (w i) * x < t from e))]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [l.eventually (lt_mem_nhds hi)] with i e
  simp only [indicator,mem_setOf_eq,if_pos hi.le,if_pos (le_of_lt (show t < Real.sqrt (w i) * x from e))]

#print axioms gaussian_scale
#print axioms gaussian_hit
#print axioms normal_tail
end
end Graviterra.Passage
