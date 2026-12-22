import TetraStereo.Gaussian.ScalarPolarityThreshold
import TetraStereo.Gaussian.ScalarNegativeDyadic
import TetraStereo.Gaussian.ScalarGaussian

/-!
# Graviterra — the standard exterior pairing on the arithmetic space

Pair every copy and every tensor word with its own coordinate, sampling
the two sides independently. Vanishing is symmetric, including on every
finite power, and taking the annihilator complements arithmetic rank.
Every ordinary dyadic action is self-adjoint for this same pairing.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Set Shear Hat ScalarIteration.Negative

variable (I : Type) [Fintype I]

def alphabet (n : ℕ) : Alphabet I n →+ Alphabet I n →+ R (depth n) where
  toFun x := {
    toFun y := ∑ i, basic (depth n) (slots n) (x i) (y i)
    map_zero' := by simp
    map_add' := by intros; simp [Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

theorem alphabet_symmetric (n : ℕ) (x y : Alphabet I n) :
    alphabet I n x y = alphabet I n y x :=
  Finset.sum_congr rfl fun _ _ => basic_symmetry _ _

theorem alphabet_balanced (n : ℕ) : Grid.Balanced (alphabet I n) :=
  Grid.cyclic fun x h =>
    Grid.dot_separates (b := basic (depth n) (slots n)) basic_nondegenerate x h

variable [Nonempty I] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

abbrev Values := Grid.Target (model I u hu) (model I u hu) (fun n => R (depth n))
def stages : Grid.Biform (model I u hu) (model I u hu) (fun n => R (depth n)) :=
  alphabet I
def form : V I u hu →+ V I u hu →+ Values I u hu := Grid.lift (stages I u hu)

theorem perfect : Perfect (form I u hu) :=
  Grid.perfect (stages I u hu) (alphabet_balanced I)

theorem scalar (a : ℕ → ℤ) :
    Adjoint (form I u hu) (scalarSeq (model I u hu) a) (scalarSeq (model I u hu) a) := by
  intro x y
  apply Grid.lifted_adjoint (stages I u hu)
    (fun n => (a n : AddMonoid.End (Alphabet I n)))
    (fun n => (a n : AddMonoid.End (Alphabet I n))) _ x y
  intro n x y
  rw [AddMonoid.End.intCast_apply,AddMonoid.End.intCast_apply,map_zsmul,map_zsmul]
  rfl

theorem ordinary (c : Dyadic.Field2) :
    Adjoint (form I u hu) (action I u hu c) (action I u hu c) := by
  intro x y
  obtain ⟨a,b,hb,he⟩ := Dyadic.description (dyadic I u hu) c
  obtain ⟨z,rfl⟩ := hb.2 y
  unfold action
  rw [← scalar I u hu b _ _,he,scalar I u hu a _ _,
    Dyadic.ordinary_central _ c (has_scalar (model I u hu) b),he]

variable {J : Type} [Fintype J]

theorem transpose_zero (x y : J → V I u hu)
    (h : (∑ j, form I u hu (x j) (y j)) = 0) :
    (∑ j, form I u hu (y j) (x j)) = 0 := by
  obtain ⟨a,rfl⟩ := vector_onto (model I u hu) J x
  obtain ⟨b,rfl⟩ := vector_onto (model I u hu) J y
  unfold form at h ⊢
  rw [Grid.table_apply] at h ⊢
  have swap : Grid.table (stages I u hu) b a = Grid.flip (Grid.table (stages I u hu) a b) := by
    funext n z t
    exact Finset.sum_congr rfl fun _ _ => alphabet_symmetric I n _ _
  rw [swap]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (Grid.flip_small ((QuotientAddGroup.eq_zero_iff _).mp h))

theorem polar (P : Set (J → V I u hu)) :
    perp (form I u hu).flip P = perp (form I u hu) P :=
  Subset.antisymm (fun x h y hy => transpose_zero I u hu x y (h y hy))
    (fun x h y hy => transpose_zero I u hu y x (h y hy))

theorem reverse_perfect : Perfect (form I u hu).flip := by
  constructor
  · intro J _ P hp
    rw [polar]
    exact (perfect I u hu).named hp
  intro J _ P hp
  rw [polar]
  exact (perfect I u hu).balance hp

#print axioms alphabet_symmetric
#print axioms alphabet_balanced
#print axioms perfect
#print axioms scalar
#print axioms ordinary
#print axioms transpose_zero
#print axioms polar
#print axioms reverse_perfect

end Graviterra.Gaussian.Polarity
end
