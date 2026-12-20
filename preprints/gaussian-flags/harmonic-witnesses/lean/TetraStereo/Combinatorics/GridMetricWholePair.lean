import TetraStereo.Combinatorics.GridMetricWhole

/-! Two copies suffice for Gaussianity of *any pair of expressions*
in a block. The two may share input labels, including repeated ones. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection Replication
  ProbabilityTheory MeasureTheory
noncomputable section

variable {S : Rules} {s : Finset ℕ} (h : Output S) (T : Twin s)
  {A B : Flag (termRank S)}
local notation "G" => realized S

lemma plus_origin (A : Flag (termRank S)) : plus (G) A (origin (G)) = A := by
  symm
  apply sum_forced
  · rw [sq_symm,radial _ _ _ _ (by norm_num),sq_same]
    linarith
  · rw [scale_origin]

def other (A : Flag (termRank S)) := act (R := S) ⟨rename T.g,h.action T.g⟩ A

lemma firstCopy (A : Flag (termRank S)) : sendFlag h T.place (0 : Fin 1) A (0 : Fin 2) = A := by
  have e : (⟨rename (T.place.send ⟨(0 : Fin 1),(0 : Fin 2)⟩),h.action _⟩ : Term.rankPermutations S) = 1 := by
    apply Subtype.ext
    change rename 1 = 1
    exact rename_one
  rw [sendFlag,e,act_one]

lemma otherCopy (A : Flag (termRank S)) :
    sendFlag h T.place (0 : Fin 1) A (⟨1,by decide⟩ : Fin 2) = other h T A := rfl

lemma doubleCut (A : Flag (termRank S)) (p : ℝ) :
    (wholeMean h T.place (0 : Fin 1) A).cut p = sumCut A.cut (other h T A).cut (Real.sqrt 2 * p) := by
  change (mean (sendFlag h T.place (0 : Fin 1) A) ([0,⟨1,by decide⟩] : List (Fin 2))).cut p = _
  rw [meanCut _ (by simp),iter,iter,iter,plus_origin,firstCopy,otherCopy]
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.cast_ofNat]
  rfl

lemma localBlock {U : (Term.universal S).seqTable.family 1}
    (a : Based s A) (b : Based s B) (u : Replication.Local A.cut B.cut U) : Block s U := by
  induction u with
  | fst p => exact a p
  | snd p => exact b p
  | inf _ _ e f => exact e.inf f
  | sup _ _ e f => exact e.sup f

theorem wholeGaussian (a : Whole h T.place (0 : Fin 1) A) (b : Whole h T.place (0 : Fin 1) B) :
    IsGaussian (law (G) A B) := by
  have e : law (G) (other h T A) (other h T B) = law (G) A B :=
    act_law _ _ _
  let C : Chart (termRank S) (law (G) A B) := {
    X := (other h T A).cut
    Y := (other h T B).cut
    xanti := (other h T A).anti
    yanti := (other h T B).anti
    xmass := by rw [← e]; exact xmass _ _ _
    ymass := by rw [← e]; exact ymass _ _ _
    joint := by rw [← e]; exact joint _ _ _
  }
  have x : Based s A := by rw [← firstCopy h T A]; exact a.based (0 : Fin 2)
  have y : Based s B := by rw [← firstCopy h T B]; exact b.based (0 : Fin 2)
  have u : Based T.target (other h T A) := a.based (⟨1,by decide⟩ : Fin 2)
  have v : Based T.target (other h T B) := b.based (⟨1,by decide⟩ : Fin 2)
  have boxes : Boxes (chart (G) A B) C :=
    fun l r => blockFactor h T.dis (localBlock x y l) (localBlock u v r)
  refine gaussianOfRationalTest boxes (realized S).strict ?_ (leftLp _ _ _) (rightLp _ _ _)
  intro p q
  have eq := (Follows.sameSize h ((a.paired p).inf (b.paired q))).symm
  rw [doubleCut,doubleCut] at eq
  exact eq.trans (joint (G) A B p q)

#print axioms doubleCut
#print axioms wholeGaussian
end
end Graviterra.GridMetric
