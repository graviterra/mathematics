import TetraStereo.Gaussian.ScalarNegativeDyadic
import TetraStereo.Gaussian.ScalarNegativeCircle

/-!
# Graviterra — a perfect pairing for every arithmetic system

Write the stage alphabet as a product of finite cyclic groups. Its
dot product takes values in the common additive circle. This supplies
a separating symmetric form with the same target in every stage,
without a homogeneity hypothesis on the finite alphabets.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative.Grid

open Set Function Hat
variable {I : Type} [Fintype I] (S : Hat.System)

abbrev CircleTarget := Target S S (fun _ => UnitAddCircle)
def circleStages : Biform S S (fun _ => UnitAddCircle) :=
  fun n => (circle_pair (S.V n)).choose

def universal : Space S →+ Space S →+ CircleTarget S := lift (circleStages S)

theorem universal_perfect : Perfect (universal S) :=
  perfect (circleStages S) (fun n => (circle_pair (S.V n)).choose_spec.1)

theorem universal_scalar (a : ℕ → ℤ) :
    Adjoint (universal S) (scalarSeq S a) (scalarSeq S a) := by
  intro u v
  apply lifted_adjoint (circleStages S) (fun n => (a n : AddMonoid.End (S.V n)))
    (fun n => (a n : AddMonoid.End (S.V n))) _ u v
  intro n x y
  rw [AddMonoid.End.intCast_apply,AddMonoid.End.intCast_apply,map_zsmul,map_zsmul]
  rfl

theorem universal_zero (x y : I → Space S)
    (h : (∑ i, universal S (x i) (y i)) = 0) : (∑ i, universal S (y i) (x i)) = 0 := by
  obtain ⟨u,rfl⟩ := vector_onto S I x
  obtain ⟨w,rfl⟩ := vector_onto S I y
  unfold universal at h ⊢
  rw [table_apply] at h ⊢
  have swap : table (circleStages S) w u = flip (table (circleStages S) u w) := by
    funext n z t
    exact Finset.sum_congr rfl fun _ _ => (circle_pair (S.V n)).choose_spec.2 _ _
  rw [swap]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (flip_small ((QuotientAddGroup.eq_zero_iff _).mp h))

theorem universal_polar (P : Set (I → Space S)) :
    perp (universal S).flip P = perp (universal S) P :=
  Subset.antisymm (fun x h y hy => universal_zero S x y (h y hy))
    (fun x h y hy => universal_zero S y x (h y hy))

theorem universal_reverse : Perfect (universal S).flip := by
  constructor
  · intro I _ P hp
    rw [universal_polar]
    exact (universal_perfect S).named hp
  intro I _ P hp
  rw [universal_polar]
  exact (universal_perfect S).balance hp

#print axioms universal_perfect
#print axioms universal_scalar
#print axioms universal_zero
#print axioms universal_polar
#print axioms universal_reverse

end Graviterra.ScalarIteration.Negative.Grid
end
