import TetraStereo.Combinatorics.GridPathFatou
import TetraStereo.Combinatorics.GridMetricPlacement

/-!
# Radius and direction of a reading

On every positive sphere, the direction is a unit reading and positive
rescaling recovers the original. The squared distance splits into the
squared radial difference and the product of radii times the squared
directional distance. At the origin the latter term vanishes regardless
of the choice of direction. No Gaussian law enters the decomposition.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory ProbabilityTheory RankForcing.Table SignedSelection AlphabetPlacement
open scoped Topology NNReal
noncomputable section
variable {S : Rules} {X : ℕ → Flag (termRank S)} {A : Flag (termRank S)}
local notation "G" => realized S

def radius (A : Flag (termRank S)) := Real.sqrt (sq (G) A (origin (G)))

def direction (A : Flag (termRank S)) := scale (G) (radius A)⁻¹ A

theorem radius_nonneg (A : Flag (termRank S)) : 0 ≤ radius A := Real.sqrt_nonneg _

theorem radius_sq (A : Flag (termRank S)) : (radius A)^2 = sq (G) A (origin (G)) :=
  Real.sq_sqrt (cost_nonneg _ _ _)

theorem radius_zero (A : Flag (termRank S)) : radius A = 0 ↔ A = origin (G) := by
  rw [← sq_eq_zero_iff, radius_sq, sq_sep]

theorem radial_restore (A : Flag (termRank S)) :
    scale (G) (radius A) (direction A) = A := by
  rcases (radius_nonneg A).eq_or_lt with e|h
  · rw [← e,scale,dif_neg (lt_irrefl _)]
    exact ((radius_zero A).mp e.symm).symm
  apply Flag.ext
  intro t
  rw [scaledCut _ _ h,direction,scaledCut _ _ (inv_pos.mpr h),div_inv_eq_mul,
    div_mul_cancel₀ _ h.ne']

theorem direction_unit (h : 0 < radius A) :
    sq (G) (direction A) (origin (G)) = 1 := by
  rw [direction,radial _ _ _ _ (inv_pos.mpr h).le,sq_same,← radius_sq]
  field_simp
  ring

theorem polar_scaled {U V : Flag (termRank S)}
    (u : sq (G) U (origin (G)) = 1) (v : sq (G) V (origin (G)) = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sq (G) (scale (G) a U) (scale (G) b V) =
      (a-b)^2 + a*b*sq (G) U V := by
  rw [sq_scales _ _ _ ha hb,u,v]
  ring

theorem sq_polar (A B : Flag (termRank S)) :
    sq (G) A B = (radius A - radius B)^2 +
      radius A * radius B * sq (G) (direction A) (direction B) := by
  rcases (radius_nonneg A).eq_or_lt with a|a
  · rw [← a,zero_mul,zero_mul,add_zero,zero_sub,neg_sq,radius_sq,
      (radius_zero A).mp a.symm,sq_symm]
  rcases (radius_nonneg B).eq_or_lt with b|b
  · rw [← b,mul_zero,zero_mul,add_zero,sub_zero,radius_sq,(radius_zero B).mp b.symm]
  have eq := polar_scaled (direction_unit a) (direction_unit b) a.le b.le
  rwa [radial_restore,radial_restore] at eq

theorem radius_limit
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (X i) (X j) < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => radius (X n)) atTop (𝓝 r) := by
  have h : CauchySeq (fun n => radius (X n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨k,hk⟩ := c (ε^2) (by positivity)
    refine ⟨k,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    have e := hk i hi j hj
    rw [sq_polar] at e
    have n := mul_nonneg (mul_nonneg (radius_nonneg (X i)) (radius_nonneg (X j)))
      (cost_nonneg (G) (direction (X i)) (direction (X j)))
    nlinarith only [e,n,he,abs_nonneg (radius (X i) - radius (X j)),
      sq_abs (radius (X i) - radius (X j))]
  obtain ⟨r,f⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨r,ge_of_tendsto f (Eventually.of_forall fun i => radius_nonneg (X i)),f⟩

theorem direction_cauchy {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n => radius (X n)) atTop (𝓝 r))
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (X i) (X j) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
      sq (G) (direction (X i)) (direction (X j)) < ε := by
  intro ε he
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds (half_lt_self hr)))
  obtain ⟨k,hk⟩ := c (r/2*(r/2)*ε) (by positivity)
  refine ⟨max m k, fun i hi j hj => ?_⟩
  have e := hk i (by omega) j (by omega)
  rw [sq_polar] at e
  have p := mul_le_mul (hm i (by omega)).le (hm j (by omega)).le (half_pos hr).le
    (radius_nonneg _)
  have q := mul_le_mul_of_nonneg_right p
    (cost_nonneg (G) (direction (X i)) (direction (X j)))
  apply lt_of_mul_lt_mul_left _ (mul_nonneg (half_pos hr).le (half_pos hr).le)
  linarith only [e,q,sq_nonneg (radius (X i) - radius (X j))]

theorem Normal.rescale {v : ℝ≥0} (m : Normal A v) {a : ℝ} (ha : 0 < a) :
    Normal (scale (G) a A) (⟨a^2,sq_nonneg _⟩ * v) := by
  intro t
  have e := gaussianReal_map_const_mul (μ := 0) (v := v) a
  rw [mul_zero] at e
  rw [scaledCut _ _ ha,m,← e,map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1
  ext z
  simp only [Set.mem_preimage,Set.mem_Ici,div_le_iff₀' ha]

theorem Normal.direction {v : ℝ≥0} (m : Normal A v) (h : 0 < radius A) :
    Normal (GridMetric.direction A) 1 := by
  have unit {w : ℝ≥0} (q : Normal (GridMetric.direction A) w) :
      Normal (GridMetric.direction A) 1 := by
    have e : w = 1 := NNReal.eq ((gaussianEnergy (G) _ q).symm.trans (direction_unit h))
    rwa [← e]
  exact unit (m.rescale (inv_pos.mpr h))

#print axioms radius_sq
#print axioms radius_zero
#print axioms radial_restore
#print axioms direction_unit
#print axioms polar_scaled
#print axioms sq_polar
#print axioms radius_limit
#print axioms direction_cauchy
#print axioms Normal.rescale
#print axioms Normal.direction
end
end Graviterra.GridMetric
