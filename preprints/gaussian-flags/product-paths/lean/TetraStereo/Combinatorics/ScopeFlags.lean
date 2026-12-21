import TetraStereo.Combinatorics.ScopeCharts

/-! # One represented flag per name, with the exact local joint laws -/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric
noncomputable section
variable {ι κ : Type} [DecidableEq ι] {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "Y" => Family.series (universeOf h)
open Replication ProbabilityTheory
namespace Charts
variable (D : Charts h ι κ)
local notation "G" => realized D.globalTable
local notation "Z" => realized (Series.target (Family.series (universeOf h)))
local notation "R" => Series.reading (Family.series (universeOf h))

omit [DecidableEq ι] in
private lemma real_meet (x y : Sample h) (a b : ℝ) :
    (Y).realRules.r (.meet (.gen (x,a)) (.gen (y,b))) =
      (termRank (Y).target).r (((Y).reading x).cut a ⊓ ((Y).reading y).cut b) := by
  let T := (Term.universal (Y).target).seqTable
  rw [← show T.realize ((Y).realMark (x,a)) = _ from (Y).realizes (x,a),
    ← show T.realize ((Y).realMark (y,b)) = _ from (Y).realizes (y,b)]
  change T.r (T.meet ((Y).realMark (x,a)) ((Y).realMark (y,b))) = T.size _
  rw [← T.realize_size]
  exact congrArg T.size (Subtype.ext (T.representation.inf _ _))

variable {s : Finset ι} {x y : κ}

theorem mass (dx : D.dom x ⊆ s) (a : ℝ) :
    D.globalTable.r (.gen (x,a)) = (termRank (Y).target).r (((R) (D.eval s x)).cut a) :=
  (D.compute _ dx).trans ((Y).real_gen (D.eval s x,a))

theorem meet (dx : D.dom x ⊆ s) (dy : D.dom y ⊆ s) (a b : ℝ) :
    D.globalTable.r (.meet (.gen (x,a)) (.gen (y,b))) =
      (termRank (Y).target).r (((R) (D.eval s x)).cut a ⊓ ((R) (D.eval s y)).cut b) :=
  (D.compute _ (Finset.union_subset dx dy)).trans (real_meet (D.eval s x) (D.eval s y) a b)

def flag (x : κ) : GridMetric.Flag (termRank D.globalTable) where
  cut a := interpret D.globalTable (.gen (x,a))
  anti := by
    intro a b e
    have dx := Finset.Subset.refl (D.dom x)
    rw [interpretLe,D.mass dx,D.meet dx dx,inf_eq_left.mpr (((R) (D.eval _ x)).anti e),sub_self]
  marginal := by
    obtain ⟨μ,hμ,i,t⟩ := ((R) (D.eval (D.dom x) x)).marginal
    refine ⟨μ,hμ,i,fun a => ?_⟩
    rw [termSize,D.mass (Finset.Subset.refl (D.dom x)),t]

theorem pair_law (dx : D.dom x ⊆ s) (dy : D.dom y ⊆ s) :
    law (G) (D.flag x) (D.flag y) = law (Z) ((R) (D.eval s x)) ((R) (D.eval s y)) := by
  apply law_unique
  intro a b
  change (termRank D.globalTable).r (interpret D.globalTable (.gen (x,a)) ⊓
    interpret D.globalTable (.gen (y,b))) = _
  rw [asInf,termSize,D.meet dx dy]
  exact joint _ _ _ _ _

theorem gaussian (x y : κ) : IsGaussian (law (G) (D.flag x) (D.flag y)) := by
  let s := D.dom x ∪ D.dom y
  rw [D.pair_law (s := s) Finset.subset_union_left Finset.subset_union_right]
  exact arbitrary_pair _ _

#print axioms mass
#print axioms meet
#print axioms flag
#print axioms pair_law
#print axioms gaussian
end Charts
end
end Graviterra.Scope
