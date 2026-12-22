import TetraStereo.Gaussian.ScalarPolaritySpace
import TetraStereo.Gaussian.ScalarObserved

/-!
# Graviterra — all observed Gaussian cuts are closed under polarity

The complete cut in any arity is a direct product over both the displayed
entries and the exterior copies. Taking its annihilator imposes precisely
the complementary word conditions in the opposite frames, at every depth.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Set Shear Hat ScalarIteration.Negative

theorem product_test {W G J : Type} [AddCommGroup W] [AddCommGroup G] [Fintype J]
    (b : W →+ W →+ G) (P : J → AddSubgroup W) (y : J → W) :
    (∀ x : J → W, (∀ j, x j ∈ P j) → Grid.dot b x y = 0) ↔
    ∀ j, ∀ v ∈ P j, b v (y j) = 0 := by
  classical
  constructor
  · intro h j v hv
    have a : ∀ i, (Pi.single j v : J → W) i ∈ P i := by
      intro i
      by_cases hi : i = j
      · subst i
        simpa using hv
      rw [Pi.single_eq_of_ne hi]
      exact (P i).zero_mem
    have e := h _ a
    rw [Grid.dot,Finset.sum_eq_single j] at e
    · simpa only [Pi.single_eq_same] using e
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,map_zero]
      rfl
    simp
  intro h x hx
  exact Finset.sum_eq_zero fun j _ => h j _ (hx j)

variable {I : Type} [Fintype I] [Nonempty I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  (B : Frames I) (p : Tests I)

def dual : Frames I := fun n i => dualFrame (B n i)
def complements : Tests I :=
  fun n i => (reverse_frame (p n i) (Nat.succ_pos n) (slots n)).choose

theorem polar_test (J : Type) [Fintype J] :
    perp (form I u hu) (hat (testLabel B p J u hu)) =
      hat (testLabel (dual B) (complements p) J u hu) := by
  unfold form
  rw [Grid.polar_eq _ (alphabet_balanced I)]
  apply congrArg hat
  funext n
  apply AddSubgroup.ext
  intro y
  let A : AddSubgroup (Alphabet I n) := {
    carrier := {x | ∀ i, x i ∈ (tested B p n i).upper}
    zero_mem' := fun i => (tested B p n i).upper.zero_mem
    add_mem' := fun hx hy i => (tested B p n i).upper.add_mem (hx i) (hy i)
    neg_mem' := fun hx i => (tested B p n i).upper.neg_mem (hx i) }
  change (∀ x : J → Alphabet I n, (∀ j, x j ∈ A) → Grid.dot (alphabet I n) x y = 0) ↔
    ∀ j i, y j i ∈ (tested (dual B) (complements p) n i).upper
  rw [product_test (alphabet I n) (fun _ => A) y]
  apply forall_congr'
  intro j
  change (∀ x : Alphabet I n, (∀ i, x i ∈ (tested B p n i).upper) →
    Grid.dot (basic (depth n) (slots n)) x (y j) = 0) ↔ _
  rw [product_test (basic (depth n) (slots n)) (fun i => (tested B p n i).upper) (y j)]
  exact forall_congr' fun i =>
    (reverse_frame (p n i) (Nat.succ_pos n) (slots n)).choose_spec (B n i) (y j i)

theorem old_polar_test [Module ℚ (V I u hu)] {D : ScalarTerms.Old (V I u hu)}
    (h : Contains u hu D) :
    D.has (perp (form I u hu) (hat (testLabel B p Unit u hu))) := by
  rw [polar_test]
  exact h.scores _ _

#print axioms product_test
#print axioms polar_test
#print axioms old_polar_test

end Graviterra.Gaussian.Polarity
end
