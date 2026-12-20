import TetraStereo.Combinatorics.FrameBridgeBase

/-! # Total mass is forced even without a finite-measure hypothesis

Scaling both coefficients to zero first normalizes a diagonal law.
For cross laws the cut identities only use real-valued masses, so
infinite mass could be mistaken for zero. Eventually positive diagonal
tails exclude this degeneration before applying continuity from below.
-/
namespace Graviterra.Seed.Base
open RankForcing MeasureTheory Filter Topology Set
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    {T : Table U W} (B : Base T) {s t : Finset ℕ} {a b : Code}

theorem diagonal_prob (ha : On s a) : IsProbabilityMeasure (B.law a a) := by
  have h := B.diagonal ha (c := 0) (d := 0) le_rfl le_rfl
  rw [zero_smul,B.origin,atom] at h
  have q := congrArg (fun μ : Measure Plane => μ univ) h
  refine ⟨?_⟩
  simpa only [Measure.map_apply (by fun_prop : Measurable
    (fun x : ℝ => ((0:ℝ)*x,(0:ℝ)*x))) MeasurableSet.univ,
    preimage_univ,Measure.map_apply measurable_fst MeasurableSet.univ,
    measure_univ] using q.symm

theorem cross_prob (ha : On s a) (hb : On t b) : IsProbabilityMeasure (B.law a b) := by
  let H (n : ℕ) := {z : Plane | -(n:ℝ) ≤ z.1}
  have mo : Monotone H := by
    intro i j h z hz
    exact (neg_le_neg (Nat.cast_le.mpr h : (i:ℝ) ≤ (j:ℝ))).trans hz
  have eq : (⋃ n, H n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (-x.1)
    exact mem_iUnion.mpr ⟨n,show -(n:ℝ) ≤ x.1 by linarith⟩
  haveI := B.diagonal_prob ha
  have x := tendsto_measure_iUnion_atTop (μ := B.law a a) mo
  have y := tendsto_measure_iUnion_atTop (μ := B.law a b) mo
  rw [eq,measure_univ] at x
  rw [eq] at y
  refine ⟨tendsto_nhds_unique y (x.congr' ?_)⟩
  filter_upwards [x.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have e : (B.law a a).real (H n) = (B.law a b).real (H n) :=
    ((B.cuts ha ha).left _).symm.trans ((B.cuts (ha.mono (Finset.subset_union_left (s₂ := t)))
      (hb.mono Finset.subset_union_right)).left _)
  have pos : 0 < (B.law a b).real (H n) := by
    rw [← e]
    exact ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  have ht : B.law a b (H n) ≠ ⊤ := by
    intro ht
    simp [measureReal_def,ht] at pos
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ht).mp e

#print axioms diagonal_prob
#print axioms cross_prob
end
end Graviterra.Seed.Base
