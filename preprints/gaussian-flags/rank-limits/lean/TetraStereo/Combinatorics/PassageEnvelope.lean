import TetraStereo.Combinatorics.PassageOrder

/-! # Transporting lower bounds through a change of rank geometry

For a sequence of subspaces take the join of all syntactic tests
eventually lying below it. Directed rank continuity makes this operation
preserve binary meets. Arbitrary distributivity is not needed.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section

theorem directed_meet {L : Type*} [CompleteLattice L] {R : Rank L}
    (G : Geometry R) (up : RankDirected.Ascending R.r)
    {s : Set L} (ne : s.Nonempty) (d : DirectedOn (· ≤ ·) s)
    {V W : L} (h : ∀ U ∈ s, U ⊓ V ≤ W) : sSup s ⊓ V ≤ W := by
  have eq : sSup s ⊓ V ⊓ W = sSup s ⊓ V := by
    by_contra e
    have lt := G.strict (lt_of_le_of_ne inf_le_left e)
    have z := RankDirected.rank_sSup G.strict up ne d
    refine lt.not_ge ?_
    have b : R.r (sSup s) ≤ R.r (sSup s) - R.r (sSup s ⊓ V) + R.r (sSup s ⊓ V ⊓ W) := by
      apply z.2
      rintro _ ⟨U,u,rfl⟩
      have a := le_sSup u
      have c : U ⊓ V ≤ sSup s ⊓ V ⊓ W := le_inf (inf_le_inf_right _ a) (h U u)
      linarith only [R.restrict a V,R.mono c]
    linarith only [b]
  exact inf_eq_left.mp eq

namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)

local notation "D" => Table.seqTable (Term.universal S)
local notation "F" => Table.seqTable (Term.universal X.target)
local notation "G" => realized X.target

def eval (k : ℕ) (a : Term (ι × ℚ) 1) :=
  (D).realize ((D).run (fun i => (D).code ((X.used k i.1).cut i.2)) a)

theorem eval_rank (a : Term (ι × ℚ) 1) :
    Tendsto (fun k => (termRank S).r (X.eval k a)) along (𝓝 (X.target.r a)) := by
  apply (rankLim X.stage a).congr'
  exact Eventually.of_forall fun k => ((D).realize_size _).symm

theorem eval_meet (k : ℕ) (a b : Term (ι × ℚ) 1) :
    X.eval k (.meet a b) = X.eval k a ⊓ X.eval k b :=
  Subtype.ext ((D).representation.inf _ _)

def tests (U : ℕ → (D).family 1) : Set ((F).family 1) :=
  {V | ∃ a, interpret X.target a = V ∧ ∀ᶠ k in along, X.eval k a ≤ U k}

def envelope (U : ℕ → (D).family 1) := sSup (X.tests U)

lemma exists_test (U : ℕ → (D).family 1) : (X.tests U).Nonempty := by
  refine ⟨_,.zero 1,rfl,Eventually.of_forall fun k => ?_⟩
  have e : X.eval k (.zero 1) = ⊥ := Subtype.ext ((D).representation.bot _)
  exact e.trans_le bot_le

lemma directed (U : ℕ → (D).family 1) : DirectedOn (· ≤ ·) (X.tests U) := by
  rintro _ ⟨a,rfl,m⟩ _ ⟨b,rfl,n⟩
  refine ⟨_,⟨.join a b,rfl,?_⟩,(asSup X.target a b) ▸ le_sup_left,
    (asSup X.target a b) ▸ le_sup_right⟩
  filter_upwards [m,n] with k h1 h2
  have e : X.eval k (.join a b) = X.eval k a ⊔ X.eval k b :=
    Subtype.ext ((D).representation.sup _ _)
  exact e.trans_le (sup_le h1 h2)

lemma mono {U V : ℕ → (D).family 1} (e : ∀ k, U k ≤ V k) :
    X.envelope U ≤ X.envelope V := by
  apply sSup_le_sSup
  rintro z ⟨a,rfl,m⟩
  exact ⟨a,rfl,m.mono fun k hk => hk.trans (e k)⟩

lemma meet (U V : ℕ → (D).family 1) :
    X.envelope U ⊓ X.envelope V ≤ X.envelope (fun k => U k ⊓ V k) := by
  apply directed_meet (G) (Term.universal X.target).ascending (X.exists_test U) (X.directed U)
  rintro _ ⟨a,rfl,m⟩
  rw [inf_comm]
  apply directed_meet (G) (Term.universal X.target).ascending (X.exists_test V) (X.directed V)
  rintro _ ⟨b,rfl,n⟩
  rw [inf_comm,asInf]
  refine le_sSup ⟨.meet a b,rfl,?_⟩
  filter_upwards [m,n] with k p q
  exact (X.eval_meet k a b).trans_le (inf_le_inf p q)

#print axioms directed_meet
#print axioms eval_rank
#print axioms mono
#print axioms meet
end Series
end
end Graviterra.Passage
