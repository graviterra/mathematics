import TetraStereo.Combinatorics.MoveRank

/-! # The exact action on the limit flags

A finite-test symmetry of the inputs yields a genuine homomorphism
into the rank symmetries of the limit. It acts on all flags, including
those obtained by further metric sums and by real cuts.
-/
namespace Graviterra.Passage.Series
open Filter RankForcing RankForcing.Table GridMetric
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type} (X : Series h ι)
local notation "G" => realized X.target

def rankMove : X.movesGroup along →* Term.rankPermutations X.target where
  toFun g := ⟨withLevels g.val ℚ,X.target_move g.property⟩
  map_one' := Subtype.ext (Equiv.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ => rfl)

def flagMove : MulAction (X.movesGroup along) (Flag (termRank X.target)) where
  smul g := act (X.rankMove g)
  one_smul A := by
    change act (X.rankMove 1) A = A
    rw [map_one,act_one]
  mul_smul g f A := by
    change act (X.rankMove (g*f)) A = act (X.rankMove g) (act (X.rankMove f) A)
    rw [map_mul,act_mul]

theorem move_reading (g : X.movesGroup along) (i : ι) :
    act (X.rankMove g) (X.reading i) = X.reading (g.val i) := by
  apply GridMetric.Flag.ext
  intro t
  change RankAction.orderIso (X.rankMove g) 1 (Replication.extendQ (X.qcut i) t) =
    Replication.extendQ (X.qcut (g.val i)) t
  rw [RankAction.onRealCut]
  unfold qcut
  simp_rw [RankAction.onTerm]
  rfl

theorem move_pair (g : X.movesGroup along) (i j : ι) :
    law (G) (X.reading (g.val i)) (X.reading (g.val j)) =
      law (G) (X.reading i) (X.reading j) := by
  rw [← X.move_reading,← X.move_reading g j,act_law]

theorem move_sum (g : X.movesGroup along) (i j : ι) :
    act (X.rankMove g) (plus (G) (X.reading i) (X.reading j)) =
      plus (G) (X.reading (g.val i)) (X.reading (g.val j)) := by
  rw [act_add,X.move_reading,X.move_reading]

#print axioms rankMove
#print axioms flagMove
#print axioms move_reading
#print axioms move_pair
#print axioms move_sum
end
end Graviterra.Passage.Series
