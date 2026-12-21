import TetraStereo.Combinatorics.ScopePath

/-! # Exact addition on the union of disjoint supports

The two input names extend by zero on opposite factors. The product
path retains both original relations and is read as their sum in the
common finite geometry, with no ordering condition on the loss times.
-/
namespace Graviterra.Scope
open CubeAdapt LossGrid LossGrid.Join GridMetric Passage Radix Fintype
noncomputable section
variable {ι : Type} [DecidableEq ι] (A : ι → Type) {r s t : Finset ι}

def pair (d : Disjoint s t) : Box A (s ∪ t) ≃ Box A s × Box A t where
  toFun v := ((split A Finset.subset_union_left v).1,(split A Finset.subset_union_right v).1)
  invFun v i := if h : i.val ∈ s then v.1 ⟨i.val,h⟩
    else v.2 ⟨i.val,(Finset.mem_union.mp i.property).resolve_left h⟩
  left_inv v := by
    funext i
    dsimp only
    split <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext i
      exact dif_pos i.property
    funext i
    exact dif_neg (Finset.disjoint_left.mp d.symm i.property)

private theorem remaining (ds : s ⊆ r) (dt : t ⊆ r)
    (d : Disjoint s t) (cover : r ⊆ s ∪ t) (v w : Box A r) :
    (split A ds v).2 = (split A ds w).2 ↔ (split A dt v).1 = (split A dt w).1 := by
  rw [split_snd_eq]
  constructor
  · intro e
    exact funext fun i => e ⟨i.val,dt i.property⟩ (Finset.disjoint_left.mp d.symm i.property)
  intro e i hi
  exact congrFun e ⟨i.val,(Finset.mem_union.mp (cover i.property)).resolve_left hi⟩

namespace Name
variable {A} (x y : Name A) (d : Disjoint x.support y.support)
local notation "U" => x.support ∪ y.support
local notation "E" => Scope.pair A d

theorem left_rule (a : ℝ) (v w : Box A (U)) :
    (x.level (U) a).r v w ↔ (x.P a).r ((E) v).1 ((E) w).1 ∧
      (a ≤ 0 → ((E) v).2 = ((E) w).2) := by
  rw [x.level_iff Finset.subset_union_left,remaining A Finset.subset_union_left
    Finset.subset_union_right d (Finset.Subset.refl _) v w]
  rfl

theorem right_rule (a : ℝ) (v w : Box A (U)) :
    (y.level (U) a).r v w ↔ (a ≤ 0 → ((E) v).1 = ((E) w).1) ∧
      (y.P a).r ((E) v).2 ((E) w).2 := by
  rw [y.level_iff Finset.subset_union_right,remaining A Finset.subset_union_right
    Finset.subset_union_left d.symm (by rw [Finset.union_comm]) v w,and_comm]
  rfl

variable [∀ i, Fintype (A i)]

def joined : Name A where
  support := U
  P a := (productPath (both (axes (Box A x.support) (Box A y.support)) x.P y.P) a).comap
    (separatePair (E))
  path := pull_path (separatePair (E))
    (couple (axes (Box A x.support) (Box A y.support)) x.path y.path)

theorem joined_support : (x.joined y d).support = (U) := rfl

theorem joined_rule (a : ℝ) (v w : Box A (U)) :
    ((x.joined y d).level (U) a).r v w ↔
      (x.P a).r ((E) v).1 ((E) w).1 ∧ (y.P a).r ((E) v).2 ((E) w).2 := by
  have b : (x.joined y d).level (U) = (x.joined y d).P := (x.joined y d).level_self
  rw [b]
  exact split_rule (E) x.P y.P a v w

theorem joined_read [∀ i, Nonempty (A i)] {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Radix.Clock) (u : ∀ k, Fin (c.width k (Fintype.card (Box A (x.support ∪ y.support)))) ↪ ℕ) :
    reading h c u ((x.joined y d).valid (U)) =
      plus (GridMetric.realized (Passage.universeOf h).series.target)
        (reading h c u (x.valid (U))) (reading h c u (y.valid (U))) := by
  exact LossGrid.disjoint_sum h c (E) u x.path y.path (x.valid (U)) (y.valid (U))
    ((x.joined y d).valid (U)) (x.left_rule y d) (x.right_rule y d) (x.joined_rule y d)

#print axioms left_rule
#print axioms right_rule
#print axioms joined
#print axioms joined_support
#print axioms joined_rule
#print axioms joined_read
end Name
#print axioms pair
end
end Graviterra.Scope
