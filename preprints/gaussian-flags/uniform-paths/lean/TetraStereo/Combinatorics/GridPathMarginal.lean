import TetraStereo.Combinatorics.GridMetricGenerated
import TetraStereo.Combinatorics.AlphabetPlacementCuts

/-! # Marginals of generated expressions and the zero-radius case -/
namespace Graviterra.GridMetric
open MeasureTheory ProbabilityTheory Replication RankForcing.Table SignedSelection
  AlphabetPlacement
open scoped NNReal
noncomputable section
variable {S : Rules} {h : Output S} {A B : Flag (termRank S)}
local notation "G" => realized S

theorem normal_of_centered (a : average A = 0) (pair : IsGaussian (law (G) A B)) :
    Normal A (sq (G) A (origin (G))).toNNReal := by
  let v := (variance Prod.fst (law (G) A B)).toNNReal
  have e := (average_real A measurable_fst (leftLp (G) A B) (xmass (G) A B)).symm.trans a
  have d : (law (G) A B).map Prod.fst = gaussianReal 0 v := by
    have p := pair.map_eq_gaussianReal (ContinuousLinearMap.fst ℝ ℝ ℝ)
    change (law (G) A B).map Prod.fst = gaussianReal (∫ z, z.1 ∂law (G) A B) v at p
    rwa [e] at p
  have m : Normal A v := by
    intro t
    rw [← d, map_measureReal_apply measurable_fst measurableSet_Ici, xmass (G) A B]
    rfl
  rwa [gaussianEnergy (G) _ m, Real.toNNReal_coe]

theorem Generated.normal (x : Generated h A) :
    Normal A (sq (G) A (origin (G))).toNNReal :=
  normal_of_centered (generatedCenter x) (generatedGaussian x x)

/-- No continuity of the cut at zero is required when the variance vanishes. -/
theorem zeroPair {v w : ℝ≥0} (a : Normal A v) (b : Normal B w)
    (zero : v = 0 ∨ w = 0) : IsGaussian (law (G) A B) := by
  suffices eq : law (G) A B = (gaussianReal 0 v).prod (gaussianReal 0 w) by
    rw [eq]
    infer_instance
  apply law_unique
  intro p q
  change _ = ((gaussianReal 0 v).prod (gaussianReal 0 w)).real (Set.Ici p ×ˢ Set.Ici q)
  rw [measureReal_prod_prod, ← a, ← b]
  rcases zero with rfl|rfl
  · have e := (sq_sep (G) A (origin (G))).mp (gaussianEnergy (G) A a)
    rw [e]
    change (termRank S).r ((if p ≤ 0 then ⊤ else ⊥) ⊓ _) =
      (termRank S).r (if p ≤ 0 then ⊤ else ⊥) * _
    split <;> simp [(G).top, (G).bot]
  · have e := (sq_sep (G) B (origin (G))).mp (gaussianEnergy (G) B b)
    rw [e]
    change (termRank S).r (_ ⊓ (if q ≤ 0 then ⊤ else ⊥)) =
      _ * (termRank S).r (if q ≤ 0 then ⊤ else ⊥)
    split <;> simp [(G).top, (G).bot]

#print axioms normal_of_centered
#print axioms Generated.normal
#print axioms zeroPair
end
end Graviterra.GridMetric
