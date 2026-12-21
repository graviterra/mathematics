import TetraStereo.Combinatorics.ProductEquivWords
import TetraStereo.Combinatorics.ProductEquivMotion
import TetraStereo.Combinatorics.SampleExpressions

/-! # Simultaneous path transport between equivalent finite alphabets

The source and target may have different types. A single sequence of
permutations acts inside the common physical support, before choosing
any paths. Their independently chosen digit codes may be unrelated.
-/
namespace Graviterra.LossGrid
open Fintype CubeAdapt Radix GridMetric SignedSelection Passage
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S) {A B : Type}
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (c : Clock)
  (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
  (v : ∀ k, Fin (c.width k (card B)) ↪ ℕ) (f : A ≃ B)
  (same : ∀ k, Finset.univ.map (u k) = Finset.univ.map (v k))

include same

theorem equiv_motion :
    ∃ g : ℕ → SignedOrbit.Perm,
      (∀ k, SignedOrbit.Within (Finset.univ.map (u k)) (g k).val) ∧
      ∀ {P : ℝ → Setoid A} {Q : ℝ → Setoid B} (p : Path P) (q : Path Q),
        (∀ t x y, (P t).r x y ↔ (Q t).r (f x) (f y)) →
        act (Sample.action h g) (reading h c u p) = reading h c v q := by
  have widths : (fun k => c.width k (card A)) = (fun k => c.width k (card B)) := by
    rw [card_congr f]
  obtain ⟨g,w,ok⟩ := Across.dense_motion h widths u v same (Across.route c f)
  refine ⟨g,w,?_⟩
  intro P Q p q relation
  let X := Classical.choice (exists_code p)
  let Y := Classical.choice (exists_code q)
  obtain ⟨K,d,m⟩ := Across.dense_match c f X Y relation
  exact ok (X.package c u) (Y.package c v) rfl rfl rfl rfl K d m

theorem equiv_tests {ι : Type} {P : ι → ℝ → Setoid A} {Q : ι → ℝ → Setoid B}
    (p : ∀ i, Path (P i)) (q : ∀ i, Path (Q i))
    (relation : ∀ i t x y, (P i t).r x y ↔ (Q i t).r (f x) (f y)) :
    Sample.AllTests (fun i => sample h c u (p i)) (fun i => sample h c v (q i)) := by
  obtain ⟨g,_,move⟩ := equiv_motion h c u v f same
  exact Sample.action_tests (Sample.action h g) fun i => move (p i) (q i) (relation i)

#print axioms equiv_motion
#print axioms equiv_tests
end
end Graviterra.LossGrid
