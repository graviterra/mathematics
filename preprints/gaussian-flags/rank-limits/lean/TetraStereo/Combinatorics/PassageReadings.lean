import TetraStereo.Combinatorics.PassageSeries

/-! # Closed real readings in the limiting geometry

The marginal supplies the continuity needed to recover every
rational cut, including the median of a point mass.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section
namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)
local notation "G" => realized X.target

def aux (i : ι) := (gaussianReal 0 (X.var i)).prod (gaussianReal 0 (X.var i))

instance prob (i : ι) : IsProbabilityMeasure (X.aux i) := by unfold aux; infer_instance

lemma first (i : ι) (p : ℝ) :
    (X.aux i).real {z | p ≤ z.1} = (gaussianReal 0 (X.var i)).real (Set.Ici p) := by
  have e : {z : Plane | p ≤ z.1} = Set.Ici p ×ˢ (Set.univ : Set ℝ) := by ext; simp
  rw [e,aux,measureReal_prod_prod,probReal_univ,mul_one]

lemma test (i : ι) (p : ℚ) :
    (termRank X.target).r (X.qcut i p) = (X.aux i).real {z | p ≤ z.1} := by
  rw [qcut,termSize,X.marginal,X.first]

lemma real_mass (i : ι) (p : ℝ) :
    (termRank X.target).r (extendQ (X.qcut i) p) =
      (gaussianReal 0 (X.var i)).real (Set.Ici p) :=
  (oneRank (R := termRank X.target) (G).strict (G).down (X.decreasing i)
    measurable_fst (X.test i) p).trans (X.first i p)

def reading (i : ι) : Flag (termRank X.target) where
  cut := extendQ (X.qcut i)
  anti := extendAnti _
  marginal := ⟨gaussianReal 0 (X.var i),inferInstance,
    memLp_id_gaussianReal' 2 (by simp),X.real_mass i⟩

lemma mass (i : ι) (p : ℝ) : (termRank X.target).r ((X.reading i).cut p) =
    (gaussianReal 0 (X.var i)).real (Set.Ici p) := X.real_mass i p

lemma rational (i : ι) (p : ℚ) :
    (X.reading i).cut p = interpret X.target (letter i p) :=
  recover (R := termRank X.target) (G).strict (G).down (X.decreasing i)
    measurable_fst (X.test i) p

lemma center (i : ι) : average (X.reading i) = 0 := by
  rw [average_real (X.reading i) (μ := gaussianReal 0 (X.var i)) measurable_id'
    (memLp_id_gaussianReal' 2 (by simp)) (X.mass i),integral_id_gaussianReal]

lemma energy (i : ι) : sq (G) (X.reading i) (origin (G)) = (X.var i : ℝ) :=
  gaussianEnergy _ _ (X.mass i)

lemma intersection (i j : ι) (p q : ℚ) :
    Tendsto (fun k => (termRank S).r ((X.used k i).cut p ⊓ (X.used k j).cut q)) along
      (𝓝 ((termRank X.target).r ((X.reading i).cut p ⊓ (X.reading j).cut q))) := by
  rw [X.rational,X.rational,asInf,termSize]
  apply (rankLim X.stage (.meet (letter i p) (letter j q))).congr'
  exact Eventually.of_forall fun k => cut_meet S
    (fun a : ι × ℚ => X.used k a.1) (fun a => a.2) (i,p) (j,q)

#print axioms reading
#print axioms mass
#print axioms rational
#print axioms center
#print axioms energy
#print axioms intersection
end Series
end
end Graviterra.Passage
