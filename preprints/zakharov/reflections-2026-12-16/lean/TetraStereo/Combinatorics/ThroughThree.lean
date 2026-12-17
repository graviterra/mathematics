import TetraStereo.Combinatorics.GeoClass
import TetraStereo.Combinatorics.WidePlane

/-!
# Stabilization through dimension three

The sole inputs to the induction are the finite character obstruction, the
slice argument and specialization in codimension one. No small-polytope
classification or numerical evaluation of L is needed.
-/
namespace Zakharov

open Filter Finset
open scoped Classical

theorem test_dimension {d : ℕ}
    (h : ∀ _ : Family d (L d+1), L d+1 ≤ L d) : Stabilizes d := by
  rw [stabilizes_iff, ← family_iff]
  rintro ⟨f⟩
  exact Nat.not_succ_le_self _ (h f)

theorem stable_one : Stabilizes 1 := by
  apply test_dimension
  intro f
  refine f.highRank (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) ?_
  refine Eventually.of_forall fun j c a h => ⟨?_,fun i => Fin.elim0 i⟩
  simpa using h 0

theorem stable_two : Stabilizes 2 := by
  apply test_dimension
  intro f
  letI : Nontrivial (Fin (L 2 + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp; exact L_positive 2)
  obtain ⟨b,hb,hi⟩ := f.first_row
  exact f.highRank b hb hi

theorem stable_three : Stabilizes 3 := by
  apply test_dimension
  intro f
  obtain ⟨b,hb,hi⟩ := f.plane stable_two (Nat.lt_succ_of_le (dimension_step 2))
  exact f.highRank b hb hi

/-- In dimension four a counterexample would have precisely two independent
nonconstant global bounded rows, modulo the constants. -/
theorem rank_four_failure (h : ¬ Stabilizes 4) :
    ∃ f : Family 4 (L 4 + 1),
      (∃ b : Fin 2 → Row (Fin (L 4 + 1)), (∀ i, f.Global (b i)) ∧ f.Free b) ∧
      (∀ b : Fin 3 → Row (Fin (L 4 + 1)), (∀ i, f.Global (b i)) → ¬ f.Free b) := by
  obtain ⟨f,_⟩ := failure h
  refine ⟨f,f.plane stable_three (Nat.lt_succ_of_le (dimension_step 3)),?_⟩
  exact fun b hb hi => Nat.not_succ_le_self _ (f.highRank b hb hi)

assert_kernel_only stable_one
assert_kernel_only stable_two
assert_kernel_only stable_three
assert_kernel_only rank_four_failure
end Zakharov
