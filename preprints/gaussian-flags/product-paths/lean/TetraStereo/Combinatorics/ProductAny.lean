import TetraStereo.Combinatorics.ProductEquiv
import TetraStereo.Combinatorics.ProductRelocate

/-! # Equivalent finite alphabets at arbitrary physical placements

First implement the alphabet bijection on the original support. Then
move the target alphabet to its prescribed positions. Both choices
precede every path, threshold and matrix test.
-/
namespace Graviterra.LossGrid
open Fintype CubeAdapt Radix GridMetric SignedSelection Passage RankForcing
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S) {A B : Type}
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (c : Clock)
  (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
  (v : ∀ k, Fin (c.width k (card B)) ↪ ℕ) (f : A ≃ B)
local notation "Y" => Family.series (universeOf h)

theorem equiv_any :
    ∃ σ : Term.rankPermutations (Y).target,
      ∀ {P : ℝ → Setoid A} {Q : ℝ → Setoid B} (p : Path P) (q : Path Q),
        (∀ t x y, (P t).r x y ↔ (Q t).r (f x) (f y)) →
        act σ (reading h c u p) = reading h c v q := by
  have exists_row : ∃ w : ∀ k, Fin (c.width k (card B)) ↪ ℕ,
      ∀ k, Finset.univ.map (u k) = Finset.univ.map (w k) := by
    rw [← card_congr f]
    exact ⟨u,fun _ => rfl⟩
  obtain ⟨w,same⟩ := exists_row
  obtain ⟨g,_,move⟩ := equiv_motion h c u w f same
  obtain ⟨r,turn⟩ := Join.relocate_views h c (fun _ : Unit => B) (fun _ => w) (fun _ => v)
    (fun k _ _ _ _ => (w k).injective.eq_iff.trans (v k).injective.eq_iff.symm)
  refine ⟨Sample.action h r * Sample.action h g,?_⟩
  intro P Q p q rel
  rw [act_mul,move p q rel]
  exact (Sample.action_read h r (sample h c w q)).trans (congrArg (Y).reading (turn () q))

theorem equiv_any_tests {ι : Type} {P : ι → ℝ → Setoid A} {Q : ι → ℝ → Setoid B}
    (p : ∀ i, Path (P i)) (q : ∀ i, Path (Q i))
    (relation : ∀ i t x y, (P i t).r x y ↔ (Q i t).r (f x) (f y)) :
    Sample.AllTests (fun i => sample h c u (p i)) (fun i => sample h c v (q i)) := by
  obtain ⟨σ,move⟩ := equiv_any h c u v f
  exact Sample.action_tests σ fun i => move (p i) (q i) (relation i)

#print axioms equiv_any
#print axioms equiv_any_tests
end
end Graviterra.LossGrid
