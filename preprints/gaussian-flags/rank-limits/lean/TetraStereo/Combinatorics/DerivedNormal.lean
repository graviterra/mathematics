import TetraStereo.Combinatorics.PassageNormal

/-! # Centered normal marginals in a rank cone

The pair law of the two summands must be Gaussian. Its covariance can
be arbitrary, including the case of exact cancellation.
-/
namespace Graviterra.Passage
open GridMetric Replication MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section

variable {L : Type} [CompleteLattice L] {R : Rank L}

def NormalAt (G : Geometry R) (A : Flag R) : Prop :=
  ∀ t, R.r (A.cut t) = (gaussianReal 0 (sq G A (origin G)).toNNReal).real (Ici t)

variable {G : Geometry R} {A B : Flag R}

theorem NormalAt.of_marginal {v : ℝ≥0}
    (a : ∀ t, R.r (A.cut t) = (gaussianReal 0 v).real (Ici t)) :
    NormalAt G A := by
  unfold NormalAt
  rwa [AlphabetPlacement.gaussianEnergy G A a, Real.toNNReal_coe]

theorem NormalAt.center (a : NormalAt G A) : average A = 0 := by
  rw [average_real A (μ := gaussianReal 0 (sq G A (origin G)).toNNReal)
    measurable_id' (memLp_id_gaussianReal' 2 (by simp)) a, integral_id_gaussianReal]

theorem normal_origin (G : Geometry R) : NormalAt G (origin G) := by
  refine NormalAt.of_marginal (v := 0) ?_
  intro t
  rw [gaussianReal_zero_var]
  change R.r (if t ≤ 0 then ⊤ else ⊥) = _
  by_cases h : t ≤ 0 <;> simp [h,G.top,G.bot,measureReal_def,Set.indicator]

theorem NormalAt.scale (a : NormalAt G A) {c : ℝ} (hc : 0 ≤ c) :
    NormalAt G (scale G c A) := by
  rcases hc.eq_or_lt with eq | pos
  · subst c
    rw [GridMetric.scale,dif_neg (lt_irrefl _)]
    exact normal_origin G
  let v := (sq G A (origin G)).toNNReal
  refine NormalAt.of_marginal (v := ⟨c^2,sq_nonneg _⟩ * v) ?_
  intro t
  have h := gaussianReal_map_const_mul (μ := 0) (v := v) c
  rw [mul_zero] at h
  rw [scaledCut G A pos,a,← h,map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1
  ext z
  simp only [Set.mem_preimage,Set.mem_Ici,div_le_iff₀' pos]

theorem normal_plus (a : average A = 0) (b : average B = 0)
    (pair : IsGaussian (law G A B)) : NormalAt G (plus G A B) := by
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  let v := (variance f (law G A B)).toNNReal
  have e : (∫ z, f z ∂law G A B) = 0 := by
    change (∫ z, z.1 + z.2 ∂law G A B) = 0
    rw [integral_add ((leftLp G A B).integrable (by norm_num))
        ((rightLp G A B).integrable (by norm_num)),
      ← average_real A measurable_fst (leftLp G A B) (xmass G A B),
      ← average_real B measurable_snd (rightLp G A B) (ymass G A B),a,b,add_zero]
  have p : (law G A B).map f = gaussianReal 0 v := by
    have h := pair.map_eq_gaussianReal f
    rwa [e] at h
  refine NormalAt.of_marginal (v := v) ?_
  intro t
  rw [← p,map_measureReal_apply f.continuous.measurable measurableSet_Ici]
  exact sumRank G.strict G.down A.anti B.anti measurable_fst measurable_snd
    (xmass G A B) (joint G A B) t

theorem NormalAt.plus (a : NormalAt G A) (b : NormalAt G B)
    (pair : IsGaussian (law G A B)) : NormalAt G (plus G A B) :=
  normal_plus a.center b.center pair

#print axioms NormalAt.of_marginal
#print axioms NormalAt.center
#print axioms normal_origin
#print axioms NormalAt.scale
#print axioms normal_plus
#print axioms NormalAt.plus
end
end Graviterra.Passage
