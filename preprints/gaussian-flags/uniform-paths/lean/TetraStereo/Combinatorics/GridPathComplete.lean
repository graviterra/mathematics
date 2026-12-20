import TetraStereo.Combinatorics.GridPathRadius
import TetraStereo.Combinatorics.GridPathUniform

/-!
# Completeness of the flags with centered Gaussian marginal

The variances may vary, and a sequence may meet the origin infinitely
often. Positive limiting radius permits normalization on a tail. Zero
radius gives the origin directly. Convergence of all cuts at the
origin is equivalent to being eventually the origin.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory ProbabilityTheory RankForcing.Table SignedSelection AlphabetPlacement
open scoped Topology NNReal
noncomputable section
variable {S : Rules} {X : ℕ → Flag (termRank S)} {A : Flag (termRank S)}
local notation "G" => realized S

theorem normalMetricLimit
    (m : ∀ i, ∃ v : ℝ≥0, Normal (X i) v)
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (X i) (X j) < ε) :
    ∃ A, ∃ v : ℝ≥0, Normal A v ∧
      Tendsto (fun n => sq (G) (X n) A) atTop (𝓝 0) ∧
      Tendsto (fun n => sq (G) (X n) (origin (G))) atTop (𝓝 (v:ℝ)) := by
  obtain ⟨r,hr,l⟩ := radius_limit c
  have energy : Tendsto (fun n => sq (G) (X n) (origin (G))) atTop (𝓝 (r^2)) := by
    simpa only [radius_sq] using l.pow 2
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [zero_pow (by decide : 2 ≠ 0)] at energy
    exact ⟨_,0,normalOrigin,energy,energy⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp (l.eventually (lt_mem_nhds h))
  let Y := fun i => direction (X (max i k))
  have u (i : ℕ) : Normal (Y i) 1 := by
    obtain ⟨v,f⟩ := m (max i k)
    exact f.direction (hk _ (le_max_right i k))
  have d : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, ∀ i ≥ b, ∀ j ≥ b, sq (G) (Y i) (Y j) < ε := by
    intro ε he
    obtain ⟨b,hb⟩ := direction_cauchy h l c ε he
    exact ⟨b,fun i hi j hj => hb _ (hi.trans (le_max_left i k)) _ (hj.trans (le_max_left j k))⟩
  obtain ⟨B,f,_,p⟩ := unitMetricLimit u d
  have z := f.rescale h
  rw [mul_one] at z
  refine ⟨scale (G) r B,_,z,?_,energy⟩
  have cv := ((l.sub_const r).pow 2).add ((l.mul_const r).mul p)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at cv
  apply cv.congr'
  filter_upwards [eventually_ge_atTop k] with i hi
  have e := polar_scaled (direction_unit (hk i hi))
    (gaussianEnergy (G) B f) (radius_nonneg (X i)) h.le
  rw [radial_restore] at e
  simpa only [Y,max_eq_left hi] using e.symm

/-- The metric on the entire class with centered Gaussian marginals
is complete in the realized lattice, including the zero-variance flag. -/
theorem normalComplete (S : Rules) :
    letI := metric (realized S)
    CompleteSpace {A : Flag (termRank S) // ∃ v : ℝ≥0, Normal A v} := by
  letI := metric (realized S)
  apply Metric.complete_of_cauchySeq_tendsto
  intro Y hy
  let X := fun i => (Y i).val
  have c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (realized S) (X i) (X j) < ε := by
    intro ε he
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hy _ (Real.sqrt_pos.mpr he)
    refine ⟨k,fun i hi j hj => ?_⟩
    exact lt_of_not_ge fun bad => (hk i hi j hj).not_ge (Real.sqrt_le_sqrt bad)
  obtain ⟨A,v,f,l,_⟩ := normalMetricLimit (fun i => (Y i).property) c
  refine ⟨⟨A,v,f⟩,Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds (sq_pos_of_pos he)))
  exact ⟨k,fun i hi => (Real.sqrt_lt' he).mpr (hk i hi)⟩

private lemma gap_le (A B C : Flag (termRank S)) (t : ℝ) :
    cutGap A B t ≤ cutGap C A t + cutGap C B t := by
  let R := termRank S
  have u := R.mono (sup_le (inf_le_left (a := C.cut t) (b := A.cut t))
    (inf_le_left (a := C.cut t) (b := B.cut t)))
  have v := R.mono (inf_le_inf (inf_le_right (a := C.cut t) (b := A.cut t))
    (inf_le_right (a := C.cut t) (b := B.cut t)))
  unfold cutGap
  linarith only [u,v,R.add (C.cut t ⊓ A.cut t) (C.cut t ⊓ B.cut t)]

open Alphabet Real in
theorem Normal.cuts_of_metric {v : ℝ≥0} (m : Normal A v) (hv : v ≠ 0)
    (c : Tendsto (fun n => sq (G) (X n) A) atTop (𝓝 0)) :
    CutsTo X A ∧ UniformCuts X := by
  have pos : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  have e (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, ∀ t, cutGap A (X i) t < ε := by
    let K : ℝ := 2 * (√(2 * π * (v:ℝ)))⁻¹ + 2 * 1 * 1^2
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt).const_mul K
    rw [mul_zero] at lim
    obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds he)).exists
    have b : 0 < 2 * 1 * 1^2 / √((2^k:ℕ):ℝ) := by positivity
    filter_upwards [c.eventually (gt_mem_nhds b)] with i hi
    rw [sq_symm] at hi
    exact fun t => (gaussianGap (G) A (X i) (V := 1) (T := 1) (k := k)
      pos le_rfl m hi.le t).trans_lt hk
  constructor
  · intro t
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨k,hk⟩ := eventually_atTop.mp (e ε he)
    refine ⟨k,fun i hi => ?_⟩
    rw [Real.dist_eq,sub_zero,cutGap,inf_comm,add_comm ((termRank S).r ((X i).cut t))]
    have a := (termRank S).mono (inf_le_left (a := A.cut t) (b := (X i).cut t))
    have b := (termRank S).mono (inf_le_right (a := A.cut t) (b := (X i).cut t))
    rw [abs_of_nonneg (by linarith only [a,b])]
    exact hk i hi t
  · intro ε he
    obtain ⟨k,hk⟩ := eventually_atTop.mp (e _ (half_pos he))
    exact ⟨k,fun i hi j hj t => (gap_le _ _ A t).trans_lt
      ((add_lt_add (hk i hi t) (hk j hj t)).trans_eq (add_halves _))⟩

theorem cuts_origin_iff (m : ∀ i, ∃ v : ℝ≥0, Normal (X i) v) :
    CutsTo X (origin (G)) ↔ ∀ᶠ i in atTop, X i = origin (G) := by
  constructor
  · intro c
    have f := c.marginal 0
    have rank : (termRank S).r ((origin (G)).cut 0) = 1 := by
      change (termRank S).r (if (0:ℝ) ≤ 0 then ⊤ else ⊥) = 1
      rw [if_pos le_rfl,(G).top]
    rw [rank] at f
    filter_upwards [f.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i hi
    obtain ⟨v,w⟩ := m i
    by_cases hv : v = 0
    · subst v
      exact (sq_sep (G) _ _).mp (gaussianEnergy (G) (X i) w)
    rw [w,normal_median hv] at hi
    exact False.elim (lt_irrefl _ hi)
  · intro e t
    apply tendsto_const_nhds.congr'
    filter_upwards [e] with i hi
    simp [hi,cutGap,two_mul]

#print axioms normalMetricLimit
#print axioms normalComplete
#print axioms Normal.cuts_of_metric
#print axioms cuts_origin_iff
end
end Graviterra.GridMetric
