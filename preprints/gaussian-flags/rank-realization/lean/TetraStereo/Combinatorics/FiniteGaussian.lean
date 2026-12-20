import TetraStereo.Combinatorics.TermLaw
import TetraStereo.Combinatorics.TermMesh

/-! A numerical criterion. No real cut, vector space, strictness,
completeness, limiting replication or symmetry assumption is supplied.
The two charts must match the same probability measure on rational cuts. -/
namespace Graviterra.RankForcing.Table
open MeasureTheory ProbabilityTheory Replication
noncomputable section
variable {Λ : Type} {R : Term.Rules Λ Term.Valid}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {A B : PairData Λ}

def MeshBounds (R : Term.Rules Λ Term.Valid) (A B : PairData Λ) : Prop :=
  ∀ p q : ℚ, ∀ m : ℕ, 0 < m →
    |R.r (.meet (rationalMesh A.x B.x m p)
      (rationalMesh A.y B.y m q)) - R.r (.meet (A.x p) (A.y q))| ≤
        2 * (2/(m:ℝ)^2 + 2/(m:ℝ))

lemma meshActual (h : Matches R A μ) (k : Matches R B μ) (bounds : MeshBounds R A B) :
    MeshTest (actual h) (actual k) := by
  intro p q m hm
  rw [interpretRationalMesh R _ _ _ _ _ _ (onX h) (onX k),
      interpretRationalMesh R _ _ _ _ _ _ (onY h) (onY k),onX h,onY h,
      asInf,asInf,termSize,termSize]
  exact bounds p q m hm

theorem replicateFromTerms (h : Matches R A μ) (k : Matches R B μ) (f : Factor R A B)
    (bounds : MeshBounds R A B) : TailReplication μ :=
  tailReplicationOfRationalMesh (factorReal h k f) (Term.universal R).seqTable.sizeStrict
    (meshActual h k bounds)

theorem gaussianFromTerms (h : Matches R A μ) (k : Matches R B μ) (f : Factor R A B)
    (bounds : MeshBounds R A B) (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) :
    IsGaussian μ :=
  gaussianPair (replicateFromTerms h k f bounds) hx hy

#print axioms meshActual
#print axioms replicateFromTerms
#print axioms gaussianFromTerms
end
end Graviterra.RankForcing.Table
