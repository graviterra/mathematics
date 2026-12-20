import TetraStereo.Combinatorics.TermReindex
import TetraStereo.Combinatorics.PassageReadings

/-! # Matrix tests on a diagram with arbitrary repetitions

The action can send a generator to a different label presenting the
same subspace. Equality of subspaces, including under repeated matrix
images and inverse images, suffices.
-/
namespace Graviterra.RankForcing.RankAction
open Table
noncomputable section
variable {κ ι : Type} {R : Term.Rules ι Term.Valid} {n m : ℕ}
local notation "T" => Term.universal R

private lemma meetTerm (a b : Term ι n) :
    interpret R (.meet a b) = interpret R a ⊓ interpret R b :=
  Subtype.ext ((T).seqTable.representation.inf ((T).const a) ((T).const b))

private lemma joinTerm (a b : Term ι n) :
    interpret R (.join a b) = interpret R a ⊔ interpret R b :=
  Subtype.ext ((T).seqTable.representation.sup ((T).const a) ((T).const b))

private lemma pushTerm (t : Fin m → Fin n → ℚ) (a : Term ι n) :
    interpret R (.push t a) = image t (interpret R a) :=
  (image_realize (R := R) t ((T).const a)).symm

private lemma pullTerm (t : Fin m → Fin n → ℚ) (a : Term ι m) :
    interpret R (.pull t a) = preimage t (interpret R a) :=
  (preimage_realize (R := R) t ((T).const a)).symm

theorem diagram (σ : Term.rankPermutations R) (f g : κ → ι)
    (p : ∀ i, orderIso σ 1 (interpret R (.gen (f i))) = interpret R (.gen (g i)))
    (a : Term κ n) :
    orderIso σ n (interpret R (a.reindex f)) = interpret R (a.reindex g) := by
  induction a with
  | zero | all => rw [onTerm]; rfl
  | gen i => exact p i
  | meet x y u v => rw [Term.reindex,Term.reindex,meetTerm,meetTerm,map_inf,u,v]
  | join x y u v => rw [Term.reindex,Term.reindex,joinTerm,joinTerm,map_sup,u,v]
  | push t x u => rw [Term.reindex,Term.reindex,pushTerm,pushTerm,onImage,u]
  | pull t x u => rw [Term.reindex,Term.reindex,pullTerm,pullTerm,onPreimage,u]

#print axioms diagram
end
end Graviterra.RankForcing.RankAction

namespace Graviterra.Passage.Series
open RankForcing RankForcing.Table GridMetric
noncomputable section
variable {κ ι : Type} {S : SignedSelection.Rules} {h : SignedSelection.Output S}
    (X : Series h ι) {n : ℕ}

theorem rational_diagram (σ : Term.rankPermutations X.target) (f g : κ → ι)
    (p : ∀ i, act σ (X.reading (f i)) = X.reading (g i)) (a : Term (κ × ℚ) n) :
    X.target.r (a.reindex (Prod.map f id)) = X.target.r (a.reindex (Prod.map g id)) := by
  have e : ∀ i : κ × ℚ, RankAction.orderIso σ 1
      (interpret X.target (.gen (Prod.map f id i))) =
      interpret X.target (.gen (Prod.map g id i)) := by
    rintro ⟨i,t⟩
    change RankAction.orderIso σ 1 (interpret _ (letter (f i) t)) = interpret _ (letter (g i) t)
    rw [← X.rational,← X.rational]
    exact congrArg (fun A => A.cut (t:ℝ)) (p i)
  rw [← rankInterpret,← rankInterpret,← RankAction.size σ,RankAction.diagram σ _ _ e]

#print axioms rational_diagram
end
end Graviterra.Passage.Series
