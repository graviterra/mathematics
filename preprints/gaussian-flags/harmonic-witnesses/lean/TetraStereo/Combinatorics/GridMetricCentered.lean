import TetraStereo.Combinatorics.GridMetricPlacement

/-! # Centering under scaling and across disjoint blocks

Only the primitive and zero readings use the normal marginal.
The two readings tested on disjoint blocks may have arbitrary laws.
-/
namespace Graviterra.GridMetric
open MeasureTheory RankForcing.Table SignedOrbit SignedSelection ProbabilityTheory
noncomputable section

theorem center_cross {S : Rules} (h : Output S) {b c : Finset ℕ} {A B : Flag (termRank S)}
    (d : Disjoint b c) (u : Based b A) (v : Based c B)
    (a : average A = 0) (k : average B = 0) : cross (realized S) A B = 0 := by
  haveI := A.marginal.choose_spec.1
  haveI := B.marginal.choose_spec.1
  rw [cross,disjointLaw h d u v A.marginal.choose_spec.2.2 B.marginal.choose_spec.2.2]
  have eq : average A * average B = 0 := by rw [a,k,mul_zero]
  exact (integral_prod_mul (μ := A.marginal.choose) (ν := B.marginal.choose)
    (fun x : ℝ => x) (fun y : ℝ => y)).trans eq

private lemma center_normal {S : Rules} {A : Flag (termRank S)} {v} (a : Normal A v) :
    average A = 0 := by
  rw [average_real A (μ := gaussianReal 0 v) measurable_id'
    (memLp_id_gaussianReal' 2 (by simp)) a,integral_id_gaussianReal]

theorem center_origin (S : Rules) : average (origin (realized S)) = 0 :=
  center_normal normalOrigin

theorem center_scale {S : Rules} {A : Flag (termRank S)} (a : average A = 0) (c : ℝ) :
    average (scale (realized S) c A) = 0 := by
  by_cases hc : 0 < c
  · have e : average (scale (realized S) c A) = c * average A := by
      rw [average_real A measurable_fst (leftLp (realized S) A A) (xmass (realized S) A A),
        ← integral_const_mul]
      apply average_real _ (by fun_prop) ((leftLp (realized S) A A).const_mul c)
      intro p
      rw [scaledCut _ _ hc,xmass (realized S) A A]
      simp only [div_le_iff₀' hc]
    rw [e,a,mul_zero]
  rw [scale,dif_neg hc]
  exact center_origin S

theorem center_primitive {S : Rules} (h : Output S) (l : Label) :
    average (primitiveFlag h l) = 0 :=
  center_normal (normal_primitive h l)

#print axioms center_cross
#print axioms center_origin
#print axioms center_scale
#print axioms center_primitive
end
end Graviterra.GridMetric
