import TetraStereo.Combinatorics.PassageNormal

/-! # Closed normal cuts along unrestricted filters

Changing from an ordinary sequence to the simultaneous selection filter
does not require a dominated convergence theorem for general filters.
Sequential continuity in the variance suffices at every regular cut.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory Set RankForcing RankForcing.Table
  GridMetric AlphabetPlacement
open scoped NNReal
noncomputable section

theorem normal_tail_continuousAt {v : ℝ≥0} {t : ℝ} (h : v ≠ 0 ∨ t ≠ 0) :
    ContinuousAt (fun u : ℝ≥0 => (gaussianReal 0 u).real (Ici t)) v := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro w c
  exact normal_tail (NNReal.tendsto_coe.mpr c) t
    (fun e f => (h.elim (fun n => n e) (fun n => n f)).elim)

theorem normal_tail_filter {ι : Type*} {l : Filter ι} {v : ℝ≥0} {w : ι → ℝ≥0}
    (c : Tendsto (fun i => (w i : ℝ)) l (𝓝 (v : ℝ))) (t : ℝ)
    (z : v = 0 → t = 0 → ∀ᶠ i in l, w i = 0) :
    Tendsto (fun i => (gaussianReal 0 (w i)).real (Ici t)) l
      (𝓝 ((gaussianReal 0 v).real (Ici t))) := by
  by_cases h : v = 0 ∧ t = 0
  · exact tendsto_const_nhds.congr'
      ((z h.1 h.2).mono fun i hi => by simp only [h.1, hi])
  exact (normal_tail_continuousAt (v := v) (t := t) (by tauto)).tendsto.comp
    (NNReal.tendsto_coe.mp c)

theorem normal_tail_along {v : ℝ≥0} {w : ℕ → ℝ≥0}
    (c : Tendsto (fun i => (w i : ℝ)) along (𝓝 (v : ℝ))) (hv : v ≠ 0) (t : ℝ) :
    Tendsto (fun i => (gaussianReal 0 (w i)).real (Ici t)) along
      (𝓝 ((gaussianReal 0 v).real (Ici t))) :=
  normal_tail_filter c t (fun h => (hv h).elim)

/-- Read a marginal directly from its metric energy, for arbitrary
generated expressions whose stage energies converge. -/
theorem hull_tail_filter {ι : Type*} {l : Filter ι} {S : SignedSelection.Rules}
    {h : SignedSelection.Output S} {Y : ι → Flag (termRank S)} {v : ℝ≥0}
    (inside : ∀ i, Y i ∈ generatedHull h)
    (c : Tendsto (fun i => sq (realized S) (Y i) (origin (realized S))) l (𝓝 (v : ℝ)))
    (t : ℝ) (reg : v ≠ 0 ∨ t ≠ 0) :
    Tendsto (fun i => (termRank S).r ((Y i).cut t)) l
      (𝓝 ((gaussianReal 0 v).real (Ici t))) := by
  let w (i : ι) := (sq (realized S) (Y i) (origin (realized S))).toNNReal
  have m (i : ι) : Normal (Y i) (w i) :=
    normal_of_centered (hullCenter (inside i)) (hullGaussian (inside i) (inside i))
  have e : Tendsto (fun i => (w i : ℝ)) l (𝓝 (v : ℝ)) := by
    simpa only [w,Real.coe_toNNReal _ (cost_nonneg _ _ _)] using c
  simp only [fun i => m i t]
  exact (normal_tail_continuousAt reg).tendsto.comp (NNReal.tendsto_coe.mp e)

#print axioms normal_tail_continuousAt
#print axioms normal_tail_filter
#print axioms normal_tail_along
#print axioms hull_tail_filter

end
end Graviterra.Passage
