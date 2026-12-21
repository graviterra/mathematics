import TetraStereo.Combinatorics.ProductReading

/-! # A single rank action splits every binary product on the same support -/
namespace Graviterra.LossGrid.Join
open CubeAdapt GridMetric Radix Fintype Passage RankForcing RankForcing.Table Replication
noncomputable section
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) (A : Bool → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ)
    {P : ℝ → Setoid (A false)} {Q : ℝ → Setoid (A true)}
    (p : Path P) (q : Path Q)
local notation "Y" => Family.series (universeOf h)
local notation "Z" => realized (Series.target (Family.series (universeOf h)))

theorem right_zero {Λ : Type} {R : Term.Rules Λ Term.Valid} (X : Flag (termRank R)) :
    plus (realized R) X (origin (realized R)) = X := by
  symm
  apply sum_forced
  · rw [sq_symm,radial _ _ _ _ (by norm_num),sq_same]
    linarith
  · rw [scale_origin]

theorem left_zero {Λ : Type} {R : Term.Rules Λ Term.Valid} (X : Flag (termRank R)) :
    plus (realized R) (origin (realized R)) X = X :=
  (show plus (realized R) (origin (realized R)) X =
    plus (realized R) X (origin (realized R)) from
    GridMetric.Flag.ext fun _ => sumComm _ _ _).trans (right_zero X)

def both (P : ℝ → Setoid (A false)) (Q : ℝ → Setoid (A true)) :
    ∀ i, ℝ → Setoid (A i)
  | false => P
  | true => Q

def couple (p : Path P) (q : Path Q) : Path (productPath (both A P Q)) :=
  product_path (by intro i; cases i; exact p; exact q)

theorem pair_read :
    act (Sample.action h (move c u)) (reading h c u (couple A p q)) =
      plus (Z) (reading h c (row c A u false) p) (reading h c (row c A u true) q) := by
  have b : ∀ i, Path (both A P Q i) := by intro i; cases i; exact p; exact q
  have e := product_sum c u h b (l := [false,true]) (by simp) (by decide)
  rw [Sample.sumList,Sample.sumList,Sample.sumList,right_zero] at e
  exact e

#print axioms right_zero
#print axioms left_zero
#print axioms couple
#print axioms pair_read
end
end Graviterra.LossGrid.Join
