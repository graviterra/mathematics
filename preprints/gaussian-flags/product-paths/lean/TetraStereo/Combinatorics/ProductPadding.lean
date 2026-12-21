import TetraStereo.Combinatorics.ProductPairs
import TetraStereo.Combinatorics.ProductZero

/-! # Adding disjoint paths on one product is literal metric addition

The unused factor of an input path is discrete at and below zero,
and total strictly above zero. The same rank action works for both
padded inputs and the joint path, so it cancels from the equality.
-/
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

theorem first_read :
    act (Sample.action h (move c u)) (reading h c u (couple A p (zero_path _))) =
      reading h c (row c A u false) p := by
  rw [pair_read h c A u p (zero_path _),zero_read,right_zero]

theorem second_read :
    act (Sample.action h (move c u)) (reading h c u (couple A (zero_path _) q)) =
      reading h c (row c A u true) q := by
  rw [pair_read h c A u (zero_path _) q,zero_read,left_zero]

theorem cancel_act {Λ : Type} {R : Term.Rules Λ Term.Valid} (σ : Term.rankPermutations R) :
    Function.Injective (act σ) := by
  intro X X' e
  have a := congrArg (act σ⁻¹) e
  rwa [← act_mul,← act_mul,inv_mul_cancel,act_one,act_one] at a

theorem disjoint_add :
    reading h c u (couple A p q) =
      plus (Z) (reading h c u (couple A p (zero_path _)))
        (reading h c u (couple A (zero_path _) q)) := by
  apply cancel_act (Sample.action h (move c u))
  rw [act_add,pair_read h c A u p q,first_read h c A u p,second_read h c A u q]

theorem pad_tests {κ : Type} {R : κ → ℝ → Setoid (A false)} (x : ∀ j, Path (R j)) :
    Sample.AllTests (fun j => sample h c u (couple A (x j) (zero_path _)))
      (fun j => sample h c (row c A u false) (x j)) :=
  Sample.action_tests (Sample.action h (move c u)) fun j => first_read h c A u (x j)

#print axioms first_read
#print axioms second_read
#print axioms cancel_act
#print axioms disjoint_add
#print axioms pad_tests
end
end Graviterra.LossGrid.Join
