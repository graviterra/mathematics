import TetraStereo.Combinatorics.JointCuts
import TetraStereo.Combinatorics.FiniteGaussian

/-!
# From one-dimensional input laws to the Gaussian pair

The joint measure and the vector space are outputs. Only rational
memberships, exact product equations, and finite grid inequalities
enter the rank tests. The size of a term is finite but unbounded.
-/
namespace Graviterra.RankForcing.Table
open MeasureTheory ProbabilityTheory Replication Set
noncomputable section
variable {Λ : Type} {R : Term.Rules Λ Term.Valid}
    {α β : Measure ℝ} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {A B : PairData Λ}

structure Marginals (R : Term.Rules Λ Term.Valid) (A : PairData Λ) (α β : Measure ℝ) : Prop where
  first : ∀ p q, p ≤ q → R.r ((A.x q).meet (A.x p)) = R.r (A.x q)
  second : ∀ p q, p ≤ q → R.r ((A.y q).meet (A.y p)) = R.r (A.y q)
  xmass : ∀ p : ℚ, R.r (A.x p) = α.real (Ici (p:ℝ))
  ymass : ∀ q : ℚ, R.r (A.y q) = β.real (Ici (q:ℝ))

def SamePairs (R : Term.Rules Λ Term.Valid) (A B : PairData Λ) : Prop :=
  ∀ p q, R.r (.meet (A.x p) (A.y q)) = R.r (.meet (B.x p) (B.y q))

lemma coupleTerms (h : Marginals R A α β) :
    ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧ μ.map Prod.fst = α ∧ μ.map Prod.snd = β ∧
      ∀ p q : ℚ, R.r (.meet (A.x p) (A.y q)) = μ.real {z | p ≤ z.1 ∧ q ≤ z.2} := by
  have rt : (termRank R).r ⊤ = 1 := by
    change (Term.universal R).seqTable.size (⊤ : (Term.universal R).seqTable.family 1) = 1
    rw [sizeTop]; norm_num
  have left : Antitone (fun p => interpret R (A.x p)) := by
    intro p q he
    rw [interpretLe,h.first p q he,sub_self]
  have right : Antitone (fun q => interpret R (A.y q)) := by
    intro p q he
    rw [interpretLe,h.second p q he,sub_self]
  obtain ⟨μ,pr,f,g,e⟩ := CutLaw.joint (α := α) (β := β) (termRank R) rt left right
    (fun p => (termSize R _).trans (h.xmass p)) (fun q => (termSize R _).trans (h.ymass q))
  refine ⟨μ,pr,f,g,fun p q => ?_⟩
  rw [e,asInf,termSize]

omit [IsProbabilityMeasure α] [IsProbabilityMeasure β] in
lemma withJoint {μ : Measure Plane} (h : Marginals R A α β)
    (f : μ.map Prod.fst = α) (g : μ.map Prod.snd = β)
    (eq : ∀ p q : ℚ, R.r (.meet (A.x p) (A.y q)) = μ.real {z | p ≤ z.1 ∧ q ≤ z.2}) :
    Matches R A μ := by
  refine ⟨h.first,h.second,?_,?_,eq⟩
  · intro p
    rw [h.xmass,← f,map_measureReal_apply measurable_fst measurableSet_Ici]
    rfl
  · intro q
    rw [h.ymass,← g,map_measureReal_apply measurable_snd measurableSet_Ici]
    rfl

theorem jointReplication (h : Marginals R A α β) (k : Marginals R B α β)
    (same : SamePairs R A B) (prod : Factor R A B) (mesh : MeshBounds R A B) :
    ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧ μ.map Prod.fst = α ∧ μ.map Prod.snd = β ∧
      Matches R A μ ∧ Matches R B μ ∧ TailReplication μ := by
  obtain ⟨μ,pr,f,g,e⟩ := coupleTerms h
  have a := withJoint h f g e
  have b := withJoint k f g fun p q => (same p q).symm.trans (e p q)
  exact ⟨μ,pr,f,g,a,b,replicateFromTerms a b prod mesh⟩

theorem jointGaussian (h : Marginals R A α β) (k : Marginals R B α β)
    (same : SamePairs R A B) (prod : Factor R A B) (mesh : MeshBounds R A B)
    (hx : MemLp id 2 α) (hy : MemLp id 2 β) :
    ∃ μ : Measure Plane, IsGaussian μ ∧ μ.map Prod.fst = α ∧ μ.map Prod.snd = β ∧
      Matches R A μ ∧ Matches R B μ := by
  obtain ⟨μ,pr,f,g,a,b,rep⟩ := jointReplication h k same prod mesh
  have left : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.fst) := f.symm ▸ hx
  have right : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.snd) := g.symm ▸ hy
  exact ⟨μ,gaussianPair rep (left.comp_of_map measurable_fst.aemeasurable)
    (right.comp_of_map measurable_snd.aemeasurable),f,g,a,b⟩

#print axioms coupleTerms
#print axioms jointReplication
#print axioms jointGaussian
end
end Graviterra.RankForcing.Table
