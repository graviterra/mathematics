import TetraStereo.Combinatorics.MoveAction
import TetraStereo.Combinatorics.RectSeries

/-! # Ambiguous choices of labels give a unique action

Two implementations can disagree on label names. If their images of
every reading coincide in the limiting metric, their actions agree on
the entire completed geometry, in all matrix arities.
-/
namespace Graviterra.RankForcing.RankAction
open Filter Table
noncomputable section
variable {Λ : Type} {n : ℕ} {R : Term.Rules Λ Term.Valid} {σ τ : Term.rankPermutations R}
local notation "T" => Term.universal R
local notation "D" => Table.seqTable (Term.universal R)

private theorem agree_term (e : ∀ i, interpret R (.gen (σ.val i)) = interpret R (.gen (τ.val i)))
    (a : Term Λ n) :
    (T).representation.rel (Term.rename σ.val a) = (T).representation.rel (Term.rename τ.val a) := by
  induction a with
  | zero | all => rfl
  | gen i =>
    apply le_antisymm
    · exact (Term.realized_iff R _ _).mpr ((interpretLe R _ _).mp (e i).le)
    exact (Term.realized_iff R _ _).mpr ((interpretLe R _ _).mp (e i).ge)
  | meet _ _ l r =>
    exact ((T).representation.inf _ _).trans ((congrArg₂ (· ⊓ ·) l r).trans
      ((T).representation.inf _ _).symm)
  | join _ _ l r =>
    exact ((T).representation.sup _ _).trans ((congrArg₂ (· ⊔ ·) l r).trans
      ((T).representation.sup _ _).symm)
  | push z _ u =>
    exact ((T).representation.map z _).trans ((congrArg (Submodule.map _) u).trans
      ((T).representation.map z _).symm)
  | pull z _ u =>
    exact ((T).representation.comap z _).trans ((congrArg (Submodule.comap _) u).trans
      ((T).representation.comap z _).symm)

private theorem agree_le (e : ∀ i, interpret R (.gen (σ.val i)) = interpret R (.gen (τ.val i)))
    (x : (T).Seq n) : (D).realize (stage σ x) ≤ (D).realize (stage τ x) := by
  apply ((D).representation.inc _ _).mpr
  exact tendsto_nhds_unique_of_eventuallyEq ((T).limLoss _ _) tendsto_const_nhds
    (Eventually.of_forall fun k => ((T).representation.inc _ _).mp (agree_term e (x.val k)).le)

theorem agree_all (e : ∀ i, interpret R (.gen (σ.val i)) = interpret R (.gen (τ.val i))) :
    orderIso σ n = orderIso τ n :=
  OrderIso.ext (funext fun A => le_antisymm (agree_le e ((D).code A))
    (agree_le (fun i => (e i).symm) ((D).code A)))

#print axioms agree_all
end
end Graviterra.RankForcing.RankAction

namespace Graviterra.Passage.Series
open Filter Topology RankForcing RankForcing.Table GridMetric
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type} (X : Series h ι)

theorem move_unique (g f : X.movesGroup along)
    (e : ∀ i, X.reading (g.val i) = X.reading (f.val i)) (n : ℕ) :
    RankAction.orderIso (X.rankMove g) n = RankAction.orderIso (X.rankMove f) n := by
  apply RankAction.agree_all
  rintro ⟨i,p⟩
  change interpret X.target (letter (g.val i) p) = interpret X.target (letter (f.val i) p)
  rw [← X.rational,← X.rational,e]

theorem move_ext_iff (g f : X.movesGroup along) :
    act (X.rankMove g) = act (X.rankMove f) ↔
      ∀ i, Tendsto (fun k => sq (realized S) (X.value k (g.val i)) (X.value k (f.val i)))
        along (𝓝 0) := by
  constructor
  · intro v i
    rw [← X.readout_eq,← X.move_reading,← X.move_reading f,v]
  intro v
  funext A
  apply GridMetric.Flag.ext
  intro t
  exact DFunLike.congr_fun (X.move_unique g f (fun i => (X.readout_eq _ _).mpr (v i)) 1) (A.cut t)

#print axioms move_unique
#print axioms move_ext_iff
end
end Graviterra.Passage.Series
