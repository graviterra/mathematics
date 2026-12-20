import TetraStereo.Combinatorics.RealCharts

/-! Pass from numerical rank tests on rational syntax to two genuine
real-threshold charts on the completed family of subspaces. -/
namespace Graviterra.RankForcing.Table
open MeasureTheory ProbabilityTheory Replication
noncomputable section
variable {Λ : Type} (R : Term.Rules Λ Term.Valid)
    {μ : Measure Plane} [IsProbabilityMeasure μ]

structure PairData (Λ : Type) where
  x : ℚ → Term Λ 1
  y : ℚ → Term Λ 1

inductive Built (A : PairData Λ) : Term Λ 1 → Prop
  | fst (p : ℚ) : Built A (A.x p)
  | snd (q : ℚ) : Built A (A.y q)
  | meet {a b} : Built A a → Built A b → Built A (.meet a b)
  | join {a b} : Built A a → Built A b → Built A (.join a b)

structure Matches (A : PairData Λ) (μ : Measure Plane) : Prop where
  first : ∀ p q, p ≤ q → R.r ((A.x q).meet (A.x p)) = R.r (A.x q)
  second : ∀ p q, p ≤ q → R.r ((A.y q).meet (A.y p)) = R.r (A.y q)
  xmass : ∀ p, R.r (A.x p) = μ.real {z | p ≤ z.1}
  ymass : ∀ q, R.r (A.y q) = μ.real {z | q ≤ z.2}
  joint : ∀ p q, R.r (.meet (A.x p) (A.y q)) = μ.real {z | p ≤ z.1 ∧ q ≤ z.2}

lemma termSize (a : Term Λ 1) : (termRank R).r (interpret R a) = R.r a :=
  rankInterpret R a

lemma asInf (a b : Term Λ 1) : interpret R a ⊓ interpret R b = interpret R (.meet a b) := by
  let S := Term.universal R
  exact Subtype.ext (S.seqTable.representation.inf (S.const a) (S.const b)).symm

lemma asSup (a b : Term Λ 1) : interpret R a ⊔ interpret R b = interpret R (.join a b) := by
  let S := Term.universal R
  exact Subtype.ext (S.seqTable.representation.sup (S.const a) (S.const b)).symm

variable {R} {A B : PairData Λ}

def charts (h : Matches R A μ) : RationalChart (termRank R) μ where
  X p := interpret R (A.x p)
  Y q := interpret R (A.y q)
  xanti := by
    intro p q he
    rw [interpretLe,h.first _ _ he,sub_self]
  yanti := by
    intro p q he
    rw [interpretLe,h.second _ _ he,sub_self]
  xmass p := (termSize _ _).trans (h.xmass p)
  ymass q := (termSize _ _).trans (h.ymass q)
  joint := by intro p q; rw [asInf,termSize,h.joint]

def actual (h : Matches R A μ) : Chart (termRank R) μ :=
  (charts h).extend (Term.universal R).seqTable.sizeStrict (Term.universal R).descending

lemma onX (h : Matches R A μ) (p : ℚ) :
    (actual h).X p = interpret R (A.x p) :=
  recover (R := termRank R) (Term.universal R).seqTable.sizeStrict (Term.universal R).descending
    (charts h).xanti measurable_fst (charts h).xmass p
lemma onY (h : Matches R A μ) (q : ℚ) :
    (actual h).Y q = interpret R (A.y q) :=
  recover (R := termRank R) (Term.universal R).seqTable.sizeStrict (Term.universal R).descending
    (charts h).yanti measurable_snd (charts h).ymass q

lemma localTerm (h : Matches R A μ) {U} (hu : RationalLocal (actual h) U) :
    ∃ a, Built A a ∧ U = interpret R a := by
  induction hu with
  | fst p => exact ⟨_,.fst p,onX h p⟩
  | snd q => exact ⟨_,.snd q,onY h q⟩
  | inf _ _ ih ik =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := ik
    exact ⟨_,.meet ha hb,asInf R _ _⟩
  | sup _ _ ih ik =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := ik
    exact ⟨_,.join ha hb,asSup R _ _⟩

def Factor (R : Term.Rules Λ Term.Valid) (A B : PairData Λ) :=
  ∀ a b, Built A a → Built B b → R.r (.meet a b) = R.r a * R.r b

lemma factorReal (h : Matches R A μ) (k : Matches R B μ) (f : Factor R A B) :
    RationalBoxes (actual h) (actual k) := by
  intro U V hu hv
  obtain ⟨a,ha,rfl⟩ := localTerm h hu
  obtain ⟨b,hb,rfl⟩ := localTerm k hv
  rw [asInf,termSize,termSize,termSize]
  exact f a b ha hb

#print axioms actual
#print axioms factorReal
end
end Graviterra.RankForcing.Table
