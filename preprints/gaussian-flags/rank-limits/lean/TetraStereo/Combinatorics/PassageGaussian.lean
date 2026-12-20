import TetraStereo.Combinatorics.PassageReadings
import TetraStereo.Combinatorics.RectTests

/-! # Gaussianity from one table of ranks, including singular pairs -/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section
namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)
local notation "G" => realized X.target

def pair (i j : ι) := law (G) (X.reading i) (X.reading j)
def step (k : ℕ) (i j : ι) := law (realized S) (X.used k i) (X.used k j)

instance pairProb (i j : ι) : IsProbabilityMeasure (X.pair i j) := by unfold pair; infer_instance
instance stepProb (k : ℕ) (i j : ι) : IsProbabilityMeasure (X.step k i j) := by
  unfold step; infer_instance

lemma fstLaw (i j : ι) : (X.pair i j).map Prod.fst = gaussianReal 0 (X.var i) :=
  leftLaw _ _ _ (X.mass i)

lemma sndLaw (i j : ι) : (X.pair i j).map Prod.snd = gaussianReal 0 (X.var j) := by
  apply Measure.ext_of_Ici
  intro t
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((X.pair i j).map Prod.snd).real (Set.Ici t) = (gaussianReal 0 (X.var j)).real _
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← X.mass j t, ymass (G) _ _]
  rfl

lemma rectangles (i j : ι) (p q : ℚ) :
    Tendsto (fun k => (X.step k i j).real {z | p ≤ z.1 ∧ q ≤ z.2}) along
      (𝓝 ((X.pair i j).real {z | p ≤ z.1 ∧ q ≤ z.2})) := by
  have c := X.intersection i j p q
  simp_rw [GridMetric.joint (realized S) _ _ p q,GridMetric.joint (G) _ _ p q] at c
  exact c

lemma zeroPair (i j : ι) (z : X.var i = 0 ∨ X.var j = 0) :
    X.pair i j = (gaussianReal 0 (X.var i)).prod (gaussianReal 0 (X.var j)) := by
  apply law_unique
  intro p q
  change _ = ((gaussianReal 0 (X.var i)).prod (gaussianReal 0 (X.var j))).real
    (Set.Ici p ×ˢ Set.Ici q)
  rw [measureReal_prod_prod,← X.mass,← X.mass]
  rcases z with e|e
  · have a := X.energy i
    rw [e,NNReal.coe_zero] at a
    rw [(sq_sep _ _ _).mp a]
    change (termRank X.target).r ((if p ≤ 0 then ⊤ else ⊥) ⊓ _) =
      (termRank X.target).r (if p ≤ 0 then ⊤ else ⊥) * _
    split <;> simp [(G).top,(G).bot]
  · have a := X.energy j
    rw [e,NNReal.coe_zero] at a
    rw [(sq_sep _ _ _).mp a]
    change (termRank X.target).r (_ ⊓ (if q ≤ 0 then ⊤ else ⊥)) =
      _ * (termRank X.target).r (if q ≤ 0 then ⊤ else ⊥)
    split <;> simp [(G).top,(G).bot]

theorem gaussian (i j : ι) : IsGaussian (X.pair i j) := by
  by_cases z : X.var i = 0 ∨ X.var j = 0
  · rw [X.zeroPair i j z]
    infer_instance
  refine gaussian_of_rational_rectangles ?_ ?_ ?_ (X.rectangles i j)
    (leftLp _ _ _) (rightLp _ _ _)
  · intro k
    exact centered_tail _ _ _ (hullCenter (X.inside k i)) (hullCenter (X.inside k j))
      (hullGaussian (X.inside k i) (X.inside k j))
  · rw [X.fstLaw]
    exact noAtoms_gaussianReal (not_or.mp z).1
  · rw [X.sndLaw]
    exact noAtoms_gaussianReal (not_or.mp z).2

#print axioms fstLaw
#print axioms sndLaw
#print axioms rectangles
#print axioms zeroPair
#print axioms gaussian
end Series
end
end Graviterra.Passage
