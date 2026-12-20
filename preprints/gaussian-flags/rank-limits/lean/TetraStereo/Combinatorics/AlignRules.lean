import TetraStereo.Combinatorics.SeedTable
import TetraStereo.Combinatorics.AlphabetPlacementCuts
import TetraStereo.Combinatorics.GridMetricDiagram

/-! # Reading real cuts as an entire rational rank table

Each stage can be placed in a common geometry with its successor.
Only agreement on the tested rank is needed to use that placement.
-/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedSelection AlphabetPlacement
noncomputable section
variable {Λ : Type} {n : ℕ} (S : Rules) (F H : Λ → Flag (termRank S)) (t : Λ → ℝ)
local notation "D" => Table.seqTable (Term.universal S)

def cutRules : Term.Rules Λ Term.Valid :=
  Seed.read (D) (fun k => ((Term.universal S).limConst _).trans (Term.universal_zero S k))
    (fun i => (D).code ((F i).cut (t i)))

theorem cut_gen (i : Λ) :
    (cutRules S F t).r (.gen i) = (termRank S).r ((F i).cut (t i)) := rfl

theorem cut_meet (i j : Λ) :
    (cutRules S F t).r (.meet (.gen i) (.gen j)) =
      (termRank S).r ((F i).cut (t i) ⊓ (F j).cut (t j)) := ((D).sizeInf _ _).symm

theorem cut_rank (a : Term Λ n) (U : (D).family n)
    (h : U.val = Term.eval (testAt F t) a) :
    (cutRules S F t).r a = (D).size U := by
  symm
  apply (D).measuredBy
  rw [h]
  clear h U
  induction a with
  | zero k => exact (D).representation.bot k
  | all k => exact (D).representation.top k
  | gen i => exact (D).code_spec _
  | meet x y hx hy => rw [run,(D).representation.inf,hx,hy,Term.eval]
  | join x y hx hy => rw [run,(D).representation.sup,hx,hy,Term.eval]
  | push f x hx => rw [run,(D).representation.map,hx,Term.eval]; rfl
  | pull f x hx => rw [run,(D).representation.comap,hx,Term.eval]; rfl

theorem cut_replication (h : Output S) {P : Placement}
    (c : ∀ i, Copies P (F i) (H i)) (a : Term Λ n) :
    (cutRules S F t).r a = (cutRules S H t).r a := by
  obtain ⟨U,V,u,v,e⟩ := realReplication h c t a
  rw [cut_rank S F t a U u,cut_rank S H t a V v,e]

theorem cut_code_gap (A B : Flag (termRank S)) (x : ℝ) :
    (D).d ((D).code (A.cut x)) ((D).code (B.cut x)) = cutGap A B x := by
  rw [← (D).byCodes,(D).realize_code,(D).realize_code,distance,inf_comm (B.cut x)]
  change _ = (D).size _ + (D).size _ - 2 * (D).size (_ ⊓ _)
  ring

theorem cut_budget (a : Term Λ n) :
    dist ((cutRules S F t).r a) ((cutRules S H t).r a) ≤
      Table.cost (fun i => cutGap (F i) (H i) (t i)) a := by
  rw [Real.dist_eq]
  exact ((D).rBound _ _).trans ((D).budget (fun i => (D).code ((F i).cut (t i)))
    (fun i => (D).code ((H i).cut (t i))) _ (fun i => (cut_code_gap S _ _ _).le) a)

#print axioms cutRules
#print axioms cut_gen
#print axioms cut_meet
#print axioms cut_rank
#print axioms cut_replication
#print axioms cut_code_gap
#print axioms cut_budget
end
end Graviterra.GridMetric
