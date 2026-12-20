import TetraStereo.Combinatorics.AlignRules

/-! # Renaming a whole rank test with one moving symmetry

The error pays once for each occurrence of a generator. The ambient
symmetry may change with the finite test and with the approximation stage.
-/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedSelection AlphabetPlacement
noncomputable section
variable {Λ : Type} {n : ℕ} {S : Rules}
local notation "D" => Table.seqTable (Term.universal S)

def motion (σ : Term.rankPermutations S) : Seed.Motion (D) where
  f := RankAction.stage σ
  rank := RankAction.stage_rank σ
  zero _ := rfl
  all _ := rfl
  meet _ _ := rfl
  join _ _ := rfl
  push _ _ := rfl
  pull _ _ := rfl

private theorem run_rename (x : Λ → (Term.universal S).Seq 1) (g : Equiv.Perm Λ)
    (a : Term Λ n) : (D).run x (Term.rename g a) = (D).run (fun i => x (g i)) a := by
  induction a <;> simp only [Table.run,Term.rename, *]

theorem move_bound (F : Λ → Flag (termRank S)) (t : Λ → ℝ)
    (g : Equiv.Perm Λ) (same : ∀ i, t (g i) = t i)
    (σ : Term.rankPermutations S) (a : Term Λ n) :
    dist ((cutRules S F t).r (Term.rename g a)) ((cutRules S F t).r a) ≤
      Table.cost (fun i => cutGap (F (g i)) (act σ (F i)) (t i)) a := by
  let x := fun i => (D).code ((F i).cut (t i))
  rw [Real.dist_eq]
  change |(D).r ((D).run x (Term.rename g a)) - (D).r ((D).run x a)| ≤ _
  rw [run_rename,← (motion σ).rank ((D).run x a),← (motion σ).run]
  refine ((D).rBound _ _).trans ((D).budget _ _ _ (fun i => ?_) a)
  have e : (D).realize ((motion σ).f (x i)) = (act σ (F i)).cut (t i) := rfl
  unfold x at *
  rw [same,← (D).byCodes,(D).realize_code,e,← cut_code_gap,← (D).byCodes,
    (D).realize_code,(D).realize_code]

#print axioms motion
#print axioms move_bound
end
end Graviterra.GridMetric
