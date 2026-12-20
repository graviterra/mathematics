import TetraStereo.Combinatorics.RankFamily
import TetraStereo.Combinatorics.RankDirected
import TetraStereo.Combinatorics.TermTable
import TetraStereo.Combinatorics.ReplicationGrid

/-! The ambient geometry used for the replication theorem is constructed
from finite rank rules. Suprema here are in the distinguished family. -/
namespace Graviterra.RankForcing.Table
open RationalPoints Filter Topology
noncomputable section
open Classical
variable {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : Table U W) {n m : ℕ}

instance familyComplete (n : ℕ) : CompleteLattice (T.seqTable.family n) :=
  RankDirected.complete T.seqTable.sizeStrict (T.ascending (n := n)) (T.descending (n := n))

def unitRank (z : ∀ n, T.r (T.zero n) = 0) : Replication.Rank (T.seqTable.family 1) where
  r := T.seqTable.size
  mono := T.seqTable.sizeStrict.monotone
  add := T.seqTable.sizeMod
  nonneg a := by
    have hz : ∀ k, T.seqTable.r (T.seqTable.zero k) = 0 :=
      fun k => (T.limConst _).trans (z k)
    exact (T.seqTable.sizeBot hz).ge.trans (T.seqTable.sizeStrict.monotone bot_le)
  le_one a := by
    exact (T.seqTable.sizeStrict.monotone le_top).trans
      (by rw [T.seqTable.sizeTop]; norm_num)

variable {Λ : Type} (R : Term.Rules Λ Term.Valid)
def termRank := (Term.universal R).unitRank (Term.universal_zero R)

def interpret (a : Term Λ n) := (Term.universal R).seqTable.realize ((Term.universal R).const a)

lemma rankInterpret (a : Term Λ n) :
    (Term.universal R).seqTable.size (interpret R a) = R.r a := by
  rw [interpret,realize_size]
  exact (Term.universal R).limConst _

lemma interpretLe (a b : Term Λ n) :
    interpret R a ≤ interpret R b ↔ R.r a - R.r (.meet a b) = 0 := by
  let S := Term.universal R
  change S.seqTable.representation.rel (S.const a) ≤
    S.seqTable.representation.rel (S.const b) ↔ _
  rw [S.seqTable.representation.inc]
  change S.limR (S.const a) - S.limR (S.const (S.meet a b)) = 0 ↔ _
  rw [S.limConst,S.limConst]
  rfl

#print axioms familyComplete
#print axioms termRank
#print axioms rankInterpret
#print axioms interpretLe
end
end Graviterra.RankForcing.Table
