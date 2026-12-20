import TetraStereo.Combinatorics.GridPathDouble

/-! # Gaussian closure from rational rectangle tests

The stage laws can live on unrelated tables. Only the target marginals must
be atomless. Their small-mass rational brackets control arbitrary real cuts
simultaneously, including thresholds diverging to either end of the line.
-/
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
noncomputable section

private def TestCut (s : Set ℝ) : Prop :=
  s = ∅ ∨ s = univ ∨ ∃ p : ℚ, s = Ici (p : ℝ)

private lemma TestCut.meas {s : Set ℝ} (h : TestCut s) : MeasurableSet s := by
  rcases h with rfl | rfl | ⟨_, rfl⟩
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact measurableSet_Ici

private structure Band (ρ : Measure ℝ) (ε : ℝ) where
  lo : Set ℝ
  hi : Set ℝ
  l : TestCut lo
  h : TestCut hi
  gap : ρ.real (hi \ lo) ≤ ε

private def Band.region {ρ : Measure ℝ} {ε : ℝ} (b : Band ρ ε) :=
  {p : ℝ | b.lo ⊆ Ici p ∧ Ici p ⊆ b.hi}

private lemma band_cover (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    [NoAtoms ρ] {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (Band ρ ε), ∀ p : ℝ, ∃ b ∈ s, p ∈ b.region := by
  classical
  have pos := ENNReal.ofReal_pos.mpr he
  have small {s t : Set ℝ} (h : ρ s < ENNReal.ofReal ε) (sub : t ⊆ s) : ρ.real t ≤ ε := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans h.le)
    rwa [ENNReal.toReal_ofReal he.le] at h'
  have localCover : univ ⊆ ⋃ b : Band ρ ε, interior b.region := by
    intro p _
    obtain ⟨U, sub, op, mass⟩ := ({p} : Set ℝ).exists_isOpen_lt_of_lt
      (ENNReal.ofReal ε) (show ρ {p} < _ by rwa [measure_singleton])
    obtain ⟨a, c, ⟨ap, pc⟩, inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (op.mem_nhds (sub (mem_singleton p)))
    obtain ⟨q, aq, qp⟩ := exists_rat_btwn ap
    obtain ⟨r, pr, rc⟩ := exists_rat_btwn pc
    have gap := small (t := Ici (q : ℝ) \ Ici (r : ℝ)) mass (by
      intro z hz
      exact inc ⟨aq.trans_le hz.1, (lt_of_not_ge hz.2).trans rc⟩)
    refine mem_iUnion.mpr ⟨⟨Ici r, Ici q, .inr (.inr ⟨r, rfl⟩),
      .inr (.inr ⟨q, rfl⟩), gap⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset (Ioo_mem_nhds qp pr) fun z hz =>
      ⟨Ici_subset_Ici.mpr hz.2.le, Ici_subset_Ici.mpr hz.1.le⟩
  obtain ⟨K, _, compact, mass⟩ := MeasurableSet.univ.exists_isCompact_diff_lt
    (measure_ne_top ρ univ) pos.ne'
  obtain ⟨a, ha⟩ := compact.bddBelow
  obtain ⟨d, hd⟩ := compact.bddAbove
  obtain ⟨q, hq⟩ := exists_rat_lt a
  obtain ⟨r, hr⟩ := exists_rat_gt d
  let left : Band ρ ε := ⟨Ici q, univ, .inr (.inr ⟨q, rfl⟩), .inr (.inl rfl),
    small mass fun _ hz => ⟨mem_univ _, fun hk => hz.2 (hq.le.trans (ha hk))⟩⟩
  let right : Band ρ ε := ⟨∅, Ici r, .inl rfl, .inr (.inr ⟨r, rfl⟩),
    small mass fun _ hz => ⟨mem_univ _, fun hk => hr.not_ge (le_trans hz.1 (hd hk))⟩⟩
  obtain ⟨s, cover⟩ := (isCompact_Icc (a := (q : ℝ)) (b := (r : ℝ))).elim_finite_subcover
    (fun b : Band ρ ε => interior b.region) (fun _ => isOpen_interior)
    ((subset_univ _).trans localCover)
  refine ⟨insert left (insert right s), fun p => ?_⟩
  rcases le_total p (q : ℝ) with hp | hp
  · exact ⟨left, by simp, Ici_subset_Ici.mpr hp, subset_univ _⟩
  rcases le_total (r : ℝ) p with hp' | hp'
  · exact ⟨right, by simp, empty_subset _, Ici_subset_Ici.mpr hp'⟩
  obtain ⟨b, hb, h⟩ := mem_iUnion₂.mp (cover (show p ∈ Icc (q : ℝ) r from ⟨hp, hp'⟩))
  exact ⟨b, by simp [hb], interior_subset h⟩

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

private lemma band_product {δ : ℝ} (a : Band (μ.map Prod.fst) δ)
    (b : Band (μ.map Prod.snd) δ) :
    μ.real ((a.hi ×ˢ b.hi) \ (a.lo ×ˢ b.lo)) ≤ δ + δ := by
  have sub : (a.hi ×ˢ b.hi) \ (a.lo ×ˢ b.lo) ⊆
      (Prod.fst ⁻¹' (a.hi \ a.lo)) ∪ (Prod.snd ⁻¹' (b.hi \ b.lo)) := by
    intro z hz
    by_cases hx : z.1 ∈ a.lo
    · exact Or.inr ⟨hz.1.2, fun hy => hz.2 ⟨hx, hy⟩⟩
    · exact Or.inl ⟨hz.1.1, hx⟩
  apply le_trans (measureReal_mono sub)
  apply le_trans (measureReal_union_le _ _)
  rw [← map_measureReal_apply measurable_fst (a.h.meas.diff a.l.meas),
    ← map_measureReal_apply measurable_snd (b.h.meas.diff b.l.meas)]
  exact add_le_add a.gap b.gap

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure Plane} [∀ i, IsProbabilityMeasure (ν i)]

/-- Rational tests on both marginals and their overlaps imply uniform convergence
on all real upper rectangles if the limiting marginals have no atoms. -/
theorem uniform_rational_rectangles
    (x : NoAtoms (μ.map Prod.fst)) (y : NoAtoms (μ.map Prod.snd))
    (cx : ∀ p : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1}) l (𝓝 (μ.real {z | p ≤ z.1})))
    (cy : ∀ q : ℚ, Tendsto (fun i => (ν i).real {z | q ≤ z.2}) l (𝓝 (μ.real {z | q ≤ z.2})))
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ p q : ℝ, |(ν i).real (Ici p ×ˢ Ici q) - μ.real (Ici p ×ˢ Ici q)| ≤ ε := by
  have tests {s t : Set ℝ} (hs : TestCut s) (ht : TestCut t) :
      Tendsto (fun i => (ν i).real (s ×ˢ t)) l (𝓝 (μ.real (s ×ˢ t))) := by
    rcases hs with rfl | rfl | ⟨p, rfl⟩
    · simp; exact tendsto_const_nhds
    · rcases ht with rfl | rfl | ⟨q, rfl⟩
      · simp; exact tendsto_const_nhds
      · simp [measureReal_def]; exact tendsto_const_nhds
      · rw [show (univ : Set ℝ) ×ˢ Ici (q : ℝ) = {z : Plane | q ≤ z.2} by ext; simp]
        exact cy q
    · rcases ht with rfl | rfl | ⟨q, rfl⟩
      · simp; exact tendsto_const_nhds
      · rw [show Ici (p : ℝ) ×ˢ (univ : Set ℝ) = {z : Plane | p ≤ z.1} by ext; simp]
        exact cx p
      · exact c p q
  have third : 0 < ε / 3 := by positivity
  obtain ⟨S, coverS⟩ := band_cover (μ.map Prod.fst) third
  obtain ⟨T, coverT⟩ := band_cover (μ.map Prod.snd) third
  have all : ∀ᶠ i in l, ∀ a ∈ S, ∀ b ∈ T,
      μ.real (a.lo ×ˢ b.lo) - ε/3 < (ν i).real (a.lo ×ˢ b.lo) ∧
      (ν i).real (a.hi ×ˢ b.hi) < μ.real (a.hi ×ˢ b.hi) + ε/3 := by
    refine (eventually_all_finset S).mpr fun a _ => (eventually_all_finset T).mpr fun b _ => ?_
    exact ((tests a.l b.l).eventually (lt_mem_nhds (sub_lt_self _ third))).and
      ((tests a.h b.h).eventually (gt_mem_nhds (lt_add_of_pos_right _ third)))
  filter_upwards [all] with i hi p q
  obtain ⟨a, ha, la, ua⟩ := coverS p
  obtain ⟨b, hb, lb, ub⟩ := coverT q
  have lower := prod_mono la lb
  have upper := prod_mono ua ub
  have gap := band_product a b
  rw [measureReal_diff (lower.trans upper) (a.l.meas.prod b.l.meas)] at gap
  obtain ⟨lo, up⟩ := hi a ha b hb
  exact abs_le.mpr ⟨by
    linarith only [lo, gap, measureReal_mono (μ := ν i) lower, measureReal_mono (μ := μ) upper],
    by linarith only [up, gap, measureReal_mono (μ := ν i) upper, measureReal_mono (μ := μ) lower]⟩

/-- A replicated pair law survives a rational limit with diffuse marginals.
No coupling between the stages or table for the limit is required. -/
theorem gaussian_rational_limit [l.NeBot]
    (stage : ∀ i, TailReplication (ν i))
    (x : NoAtoms (μ.map Prod.fst)) (y : NoAtoms (μ.map Prod.snd))
    (cx : ∀ p : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1}) l (𝓝 (μ.real {z | p ≤ z.1})))
    (cy : ∀ q : ℚ, Tendsto (fun i => (ν i).real {z | q ≤ z.2}) l (𝓝 (μ.real {z | q ≤ z.2})))
    (c : ∀ p q : ℚ, Tendsto (fun i => (ν i).real {z | p ≤ z.1 ∧ q ≤ z.2}) l
      (𝓝 (μ.real {z | p ≤ z.1 ∧ q ≤ z.2})))
    (u : MemLp Prod.fst 2 μ) (v : MemLp Prod.snd 2 μ) : IsGaussian μ := by
  refine gaussianPair (tailReplication_closed ?_) u v
  intro ε he
  obtain ⟨i, hi⟩ := (uniform_rational_rectangles x y cx cy c ε he).exists
  exact ⟨ν i, inferInstance, stage i, hi⟩

#print axioms uniform_rational_rectangles
#print axioms gaussian_rational_limit

end
end Graviterra.Replication
