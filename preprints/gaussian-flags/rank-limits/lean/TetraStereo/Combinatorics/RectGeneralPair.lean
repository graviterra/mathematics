import TetraStereo.Combinatorics.RectGeneralTail
import TetraStereo.Combinatorics.RectTests

/-! # Gaussian pairs for arbitrary expressions

No stage support or series index need be shared by the target expressions.
The only hypotheses on a target are its two normal marginals and, when
both variances are positive, convergence of joint rational tests.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory Set RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section

variable {ι : Type*} {l : Filter ι} {v w : ℝ≥0}

/-- Any joint law with a point-mass marginal is the product of its
marginals. Here the two marginals are centered Gaussians. -/
theorem normal_pair_degenerate {μ : Measure Plane}
    (x : μ.map Prod.fst = gaussianReal 0 v) (y : μ.map Prod.snd = gaussianReal 0 w)
    (zero : v = 0 ∨ w = 0) :
    μ = (gaussianReal 0 v).prod (gaussianReal 0 w) := by
  rcases zero with rfl | rfl
  · have a := ae_of_ae_map (μ := μ) measurable_fst.aemeasurable
      (show ∀ᵐ u ∂μ.map Prod.fst, u = 0 by rw [x,gaussianReal_zero_var]; simp)
    rw [gaussianReal_zero_var, Measure.dirac_prod, ← y,
      Measure.map_map (by fun_prop) measurable_snd]
    exact Measure.map_id.symm.trans (Measure.map_congr (a.mono fun _ h => Prod.ext h rfl))
  · have a := ae_of_ae_map (μ := μ) measurable_snd.aemeasurable
      (show ∀ᵐ u ∂μ.map Prod.snd, u = 0 by rw [y,gaussianReal_zero_var]; simp)
    rw [gaussianReal_zero_var, Measure.prod_dirac, ← x,
      Measure.map_map (by fun_prop) measurable_fst]
    exact Measure.map_id.symm.trans (Measure.map_congr (a.mono fun _ h => Prod.ext rfl h))

/-- A zero-variance column requires no convergence test at its median. -/
theorem normal_pair_limit [l.NeBot] {μ : Measure Plane} [IsProbabilityMeasure μ]
    {ν : ι → Measure Plane} [∀ i, IsProbabilityMeasure (ν i)]
    (x : μ.map Prod.fst = gaussianReal 0 v) (y : μ.map Prod.snd = gaussianReal 0 w)
    (stage : ∀ i, TailReplication (ν i))
    (c : v ≠ 0 → w ≠ 0 → ∀ p q : ℚ,
      Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
        (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2}))) :
    IsGaussian μ := by
  by_cases d : v = 0 ∨ w = 0
  · rw [normal_pair_degenerate x y d]
    infer_instance
  obtain ⟨hv, hw⟩ := not_or.mp d
  have u : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.fst) := by
    rw [x]; exact memLp_id_gaussianReal' 2 (by simp)
  have t : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.snd) := by
    rw [y]; exact memLp_id_gaussianReal' 2 (by simp)
  exact gaussian_of_rational_rectangles stage
    (by rw [x]; exact noAtoms_gaussianReal hv) (by rw [y]; exact noAtoms_gaussianReal hw)
    (c hv hw) (u.comp_of_map measurable_fst.aemeasurable) (t.comp_of_map measurable_snd.aemeasurable)

/-- The target can be any pair of normal flags, including a pair of
expressions in the simultaneous limit geometry. -/
theorem hull_pair_limit [l.NeBot] {S : SignedSelection.Rules} {h : SignedSelection.Output S}
    {L : Type} [CompleteLattice L] {R : Rank L} (G : Geometry R)
    {A B : Flag R} {Y Z : ι → Flag (termRank S)}
    (a : ∀ t, R.r (A.cut t) = (gaussianReal 0 v).real (Ici t))
    (b : ∀ t, R.r (B.cut t) = (gaussianReal 0 w).real (Ici t))
    (u : ∀ i, Y i ∈ generatedHull h) (d : ∀ i, Z i ∈ generatedHull h)
    (c : v ≠ 0 → w ≠ 0 → ∀ p q : ℚ,
      Tendsto (fun i => (termRank S).r ((Y i).cut p ⊓ (Z i).cut q)) l
        (𝓝 (R.r (A.cut p ⊓ B.cut q)))) :
    IsGaussian (law G A B) := by
  refine normal_pair_limit (l := l) (ν := fun i => law (realized S) (Y i) (Z i))
    (w := w) (leftLaw G A B a) ?_ ?_ ?_
  · apply Measure.ext_of_Ici
    intro t
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ((law G A B).map Prod.snd).real (Ici t) = (gaussianReal 0 w).real _
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← b, ymass G A B]
    rfl
  · intro i
    exact centered_tail _ _ _ (hullCenter (u i)) (hullCenter (d i)) (hullGaussian (u i) (d i))
  · intro hv hw p q
    simpa only [GridMetric.joint (realized S) _ _ p q, GridMetric.joint G A B p q]
      using c hv hw p q

#print axioms normal_pair_degenerate
#print axioms normal_pair_limit
#print axioms hull_pair_limit
end
end Graviterra.Passage
