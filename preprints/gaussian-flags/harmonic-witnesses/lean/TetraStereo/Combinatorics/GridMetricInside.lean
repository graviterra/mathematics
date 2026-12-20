import TetraStereo.Combinatorics.GridMetricLayer
import Mathlib.Probability.ConditionalProbability

/-! # Conditioning the lattice on a test cut

Condition each of two flags on the same test cut, then form their grid sum
in the interval below that cut. This conditional sum lies below the cut
of the ambient sum. Stochastic domination therefore holds for each test
separately, without simultaneous classical coupling.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory Set Replication ProbabilityTheory
open scoped Topology
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L}

def subRank {U : L} (h : 0 < R.r U) : Rank (Iic U) where
  r A := R.r A.val / R.r U
  nonneg A := div_nonneg (R.nonneg _) h.le
  le_one A := (div_le_one h).mpr (R.mono A.property)
  mono := fun _ _ e => div_le_div_of_nonneg_right (R.mono e) h.le
  add A B := by
    change R.r (A.val ⊔ B.val) / _ + R.r (A.val ⊓ B.val) / _ = _
    rw [← add_div, R.add, add_div]

theorem subGeom (G : Geometry R) {U : L} (h : 0 < R.r U) : Geometry (subRank h) where
  strict := fun _ _ e => div_lt_div_of_pos_right (G.strict e) h
  top := div_self h.ne'
  bot := by change R.r ⊥ / _ = _; rw [G.bot, zero_div]
  down := by
    intro f hf
    obtain ⟨x,g,t⟩ := G.down (fun n => (f n).val) (fun _ _ e => hf e)
    have xu : x ≤ U := (g.1 ⟨0,rfl⟩).trans (f 0).property
    refine ⟨⟨x,xu⟩, ⟨?_,?_⟩, t.div_const _⟩
    · rintro _ ⟨n,rfl⟩
      exact g.1 ⟨n,rfl⟩
    · intro z hz
      apply g.2
      rintro _ ⟨n,rfl⟩
      exact hz ⟨n,rfl⟩

def hit (t : ℝ) : Set Plane := {z | t ≤ z.1}
theorem mhit (t : ℝ) : MeasurableSet (hit t) := measurableSet_le measurable_const measurable_fst

variable (G : Geometry R) (P A B : Flag R) (t : ℝ)
def conditioned := ProbabilityTheory.cond (law G P A) (hit t)

theorem positive (h : 0 < R.r (P.cut t)) : law G P A (hit t) ≠ 0 := by
  intro e
  have k := xmass G P A t
  change R.r (P.cut t) = (law G P A (hit t)).toReal at k
  rw [e,ENNReal.toReal_zero] at k
  exact h.ne' k

theorem conditionalLp (h : 0 < R.r (P.cut t)) : MemLp Prod.snd 2 (conditioned G P A t) :=
  ((rightLp G P A).restrict (hit t)).smul_measure (ENNReal.inv_ne_top.mpr (positive G P A t h))

theorem conditionalRank (a : ℝ) :
    (conditioned G P A t).real {z | a ≤ z.2} = R.r (P.cut t ⊓ A.cut a) / R.r (P.cut t) := by
  rw [conditioned, measureReal_def, cond_apply (mhit _), ENNReal.toReal_mul,
    ENNReal.toReal_inv, joint G P A, xmass G P A t,div_eq_mul_inv,mul_comm]
  rfl

def inside (h : 0 < R.r (P.cut t)) : Flag (subRank h) := by
  letI : IsProbabilityMeasure (conditioned G P A t) :=
    cond_isProbabilityMeasure (positive G P A t h)
  exact ofScore (subRank h) (fun a => ⟨P.cut t ⊓ A.cut a,inf_le_left⟩)
    (fun _ _ e => inf_le_inf_left _ (A.anti e)) Prod.snd measurable_snd
    (conditionalLp G P A t h) (fun a => (conditionalRank G P A t a).symm)


/-- The interval sum need only be a subspace of the restricted sum.
This avoids distributing a meet over a join of unrelated subspaces. -/
lemma insideSum (h : 0 < R.r (P.cut t)) (a : ℝ) :
    (plus (subGeom G h) (inside G P A t h) (inside G P B t h)).cut a ≤
      (inside G P (plus G A B) t h).cut a := by
  let U := P.cut t
  let S := sumCut (inside G P A t h).cut (inside G P B t h).cut a
  change S.val ≤ U ⊓ sumCut A.cut B.cut a
  refine le_inf S.property (le_iInf fun n => ?_)
  let W := ⨆ p : ℚ, ⨆ q : ℚ, ⨆ _ : a-width n ≤ (p:ℝ)+q, A.cut p ⊓ B.cut q
  suffices e : S ≤ (⟨U ⊓ W,inf_le_left⟩ : Iic U) from (show S.val ≤ U ⊓ W from e).trans inf_le_right
  refine iInf_le_of_le n (iSup_le fun p => iSup_le fun q => iSup_le fun e => ?_)
  change (U ⊓ A.cut p) ⊓ (U ⊓ B.cut q) ≤ U ⊓ W
  exact le_inf (inf_le_left.trans inf_le_left)
    (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le e (inf_le_inf inf_le_right inf_le_right))))

def average {T : Type*} [CompleteLattice T] {r : Rank T} (F : Flag r) :=
  ∫ z, z ∂F.marginal.choose

lemma average_real {T : Type*} [CompleteLattice T] {r : Rank T} (F : Flag r)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → ℝ} (mx : Measurable x) (ix : MemLp x 2 μ)
    (m : ∀ q, r.r (F.cut q) = μ.real {z | q ≤ x z}) : average F = ∫ z, x z ∂μ := by
  haveI := F.marginal.choose_spec.1
  exact mean_eq measurable_id mx F.marginal.choose_spec.2.1 ix fun q =>
    (F.marginal.choose_spec.2.2 q).symm.trans (m q)

theorem average_mono {T : Type*} [CompleteLattice T] {r : Rank T} {C D : Flag r}
    (le : ∀ q, C.cut q ≤ D.cut q) : average C ≤ average D := by
  haveI := C.marginal.choose_spec.1
  haveI := D.marginal.choose_spec.1
  refine stochastic measurable_id measurable_id C.marginal.choose_spec.2.1
    D.marginal.choose_spec.2.1 (fun q => ?_)
  exact (C.marginal.choose_spec.2.2 q).symm.le.trans
    ((r.mono (le q)).trans (D.marginal.choose_spec.2.2 q).le)

theorem average_add : average (plus G A B) = average A + average B := by
  rw [average_real A measurable_fst (leftLp G A B) (xmass G A B),
    average_real B measurable_snd (rightLp G A B) (ymass G A B),
    ← integral_add ((leftLp G A B).integrable (by norm_num))
      ((rightLp G A B).integrable (by norm_num))]
  exact average_real (plus G A B) (measurable_fst.add measurable_snd)
    ((leftLp G A B).add (rightLp G A B)) (sumRank G.strict G.down A.anti B.anti
      measurable_fst measurable_snd (xmass G A B) (joint G A B))

theorem section_inside (h : 0 < R.r (P.cut t)) :
    average (inside G P A t h) = (R.r (P.cut t))⁻¹ *
      sectionMean (law G P A) Prod.fst Prod.snd t := by
  letI : IsProbabilityMeasure (conditioned G P A t) :=
    cond_isProbabilityMeasure (positive G P A t h)
  rw [average_real (inside G P A t h) measurable_snd (conditionalLp G P A t h)
      (fun a => (conditionalRank G P A t a).symm),
    conditioned, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, xmass G P A t]
  rfl

theorem section_zero (h : R.r (P.cut t) = 0) :
    sectionMean (law G P A) Prod.fst Prod.snd t = 0 := by
  have e : law G P A (hit t) = 0 := by
    apply (ENNReal.toReal_eq_zero_iff _).mp ?_ |>.resolve_right (measure_ne_top _ _)
    exact (xmass G P A t).symm.trans h
  exact setIntegral_measure_zero _ e

theorem section_add :
    sectionMean (law G P A) Prod.fst Prod.snd t + sectionMean (law G P B) Prod.fst Prod.snd t ≤
      sectionMean (law G P (plus G A B)) Prod.fst Prod.snd t := by
  rcases (R.nonneg (P.cut t)).eq_or_lt with e|h
  · rw [section_zero G P A t e.symm,section_zero G P B t e.symm,
      section_zero G P (plus G A B) t e.symm,add_zero]
  have k := average_mono (insideSum G P A B t h)
  rw [average_add,section_inside,section_inside,section_inside,← mul_add] at k
  exact le_of_mul_le_mul_left k (inv_pos.mpr h)

def cross := ∫ z, z.1*z.2 ∂law G A B

theorem cross_add : cross G P A + cross G P B ≤ cross G P (plus G A B) := by
  refine crossCompare _ _ _ (leftLp _ _ _) (rightLp _ _ _) (leftLp _ _ _)
    (rightLp _ _ _) (leftLp _ _ _) (rightLp _ _ _) ?_ (section_add G P A B)
  rw [← average_real A measurable_snd (rightLp G P A) (ymass G P A),
    ← average_real B measurable_snd (rightLp G P B) (ymass G P B),
    ← average_real (plus G A B) measurable_snd (rightLp G P (plus G A B))
      (ymass G P (plus G A B)),average_add]

#print axioms insideSum
#print axioms section_add
#print axioms cross_add

end
end Graviterra.GridMetric
