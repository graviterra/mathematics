import TetraStereo.Combinatorics.RectGaussian

/-! # The joint tests already control the marginals

A rational upper rectangle of arbitrarily large mass supplies the same
truncation for every marginal cut. Hence the stage marginals need no
separate convergence hypothesis.
-/
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
noncomputable section

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} {ν : ι → Measure Plane} [∀ i, IsProbabilityMeasure (ν i)]

private def box (p q : ℚ) : Set Plane := {z | p ≤ z.1 ∧ q ≤ z.2}

private lemma clip_limit (s : Set Plane)
    (joint : ∀ p q : ℚ, Tendsto (fun i => (ν i).real (box p q)) l (𝓝 (μ.real (box p q))))
    (clip : ∀ p q : ℚ, Tendsto (fun i => (ν i).real (s ∩ box p q)) l
      (𝓝 (μ.real (s ∩ box p q)))) :
    Tendsto (fun i => (ν i).real s) l (𝓝 (μ.real s)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have third : 0 < ε / 3 := by positivity
  obtain ⟨K, _, compact, mass⟩ := MeasurableSet.univ.exists_isCompact_diff_lt
    (measure_ne_top μ univ) (ENNReal.ofReal_pos.mpr third).ne'
  obtain ⟨a, ha⟩ := (compact.image continuous_fst).bddBelow
  obtain ⟨b, hb⟩ := (compact.image continuous_snd).bddBelow
  obtain ⟨p, hp⟩ := exists_rat_lt a
  obtain ⟨q, hq⟩ := exists_rat_lt b
  have sub : K ⊆ box p q := fun z hz =>
    ⟨hp.le.trans (ha ⟨z, hz, rfl⟩), hq.le.trans (hb ⟨z, hz, rfl⟩)⟩
  have mb : MeasurableSet (box p q) := measurableSet_Ici.prod measurableSet_Ici
  have tiny : 1 - μ.real (box p q) ≤ ε / 3 := by
    rw [← probReal_univ (μ := μ), ← measureReal_compl mb]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (show (box p q)ᶜ ⊆ univ \ K from fun z hz =>
        ⟨mem_univ z, fun hk => hz (sub hk)⟩)).trans mass.le)
    rwa [ENNReal.toReal_ofReal third.le] at h
  have gap (ρ : Measure Plane) [IsProbabilityMeasure ρ] :
      ρ.real s ≤ ρ.real (s ∩ box p q) + (1 - ρ.real (box p q)) := by
    have h := measureReal_mono (μ := ρ) (show s \ box p q ⊆ (box p q)ᶜ from fun _ hz => hz.2)
    rw [measureReal_compl mb, probReal_univ] at h
    exact (measureReal_inter_add_diff mb).symm.trans_le (add_le_add le_rfl h)
  filter_upwards [(joint p q).eventually (lt_mem_nhds (sub_lt_self _ third)),
    Metric.tendsto_nhds.mp (clip p q) _ third] with i hi hi'
  rw [Real.dist_eq, abs_lt] at hi' ⊢
  have inc : s ∩ box p q ⊆ s := inter_subset_left
  exact ⟨by linarith only [third, hi'.1, tiny, gap μ, measureReal_mono (μ := ν i) inc],
    by linarith only [hi, hi'.2, tiny, gap (ν i), measureReal_mono (μ := μ) inc]⟩

/-- Only rational *joint* observations of the approximating laws are needed.
Both marginals are recovered, even if the stages are unrelated. -/
theorem gaussian_of_rational_rectangles [l.NeBot]
    (stage : ∀ i, TailReplication (ν i))
    (x : NoAtoms (μ.map Prod.fst)) (y : NoAtoms (μ.map Prod.snd))
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    (u : MemLp Prod.fst 2 μ) (v : MemLp Prod.snd 2 μ) : IsGaussian μ := by
  refine gaussian_rational_limit stage x y ?_ ?_ c u v
  · intro r
    refine clip_limit _ c fun p q => ?_
    rw [show {z : Plane | r ≤ z.1} ∩ box p q = box (max r p) q by
      ext z; simp only [box, mem_inter_iff, mem_setOf_eq, Rat.cast_max, max_le_iff, and_assoc]]
    exact c _ _
  · intro r
    refine clip_limit _ c fun p q => ?_
    rw [show {z : Plane | r ≤ z.2} ∩ box p q = box p (max r q) by
      ext z; simp only [box, mem_inter_iff, mem_setOf_eq, Rat.cast_max, max_le_iff, and_left_comm]]
    exact c _ _

#print axioms gaussian_of_rational_rectangles

end
end Graviterra.Replication
