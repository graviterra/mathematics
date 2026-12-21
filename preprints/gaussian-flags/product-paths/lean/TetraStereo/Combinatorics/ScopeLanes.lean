import TetraStereo.Combinatorics.ScopeLanesMove
import TetraStereo.Combinatorics.ScopePair
import TetraStereo.Combinatorics.ScopeModel

/-! # Simultaneous separation of two families of names

The two supports are disjoint. Inside either support names may overlap
arbitrarily, and either family may be infinite. One rank action serves
all names, hence preserves every mixed matrix test on their readings.
-/
namespace Graviterra.Scope
open CubeAdapt LossGrid GridMetric Passage Radix Fintype RankForcing
noncomputable section
variable {ι : Type} [DecidableEq ι] {s t : Finset ι}

namespace Name
variable {A : ι → Type} [∀ i, Fintype (A i)] (x : Name A)

def atBox (s : Finset ι) : Name A := ⟨s,x.level s,x.valid s⟩

theorem atBox_eq (sub : x.support ⊆ s) (le : s ⊆ t) :
    (x.atBox s).level t = x.level t := by
  rw [x.grow_eq sub le,Name.level,dif_pos (show (x.atBox s).support ⊆ t from le)]
  rfl
end Name

variable {S : SignedSelection.Rules} (h : SignedSelection.Output S) (c : Clock)
    (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
local notation "Y" => Family.series (universeOf h)

theorem lane_action (d : Disjoint s t) :
    ∃ σ : Term.rankPermutations (Y).target,
      (∀ x : Name A, x.support ⊆ s →
        act σ ((Y).reading (view h c A (s ∪ t) x)) =
          reading h c (lane (A := Box A s) c 0) (x.valid s)) ∧
      (∀ y : Name A, y.support ⊆ t →
        act σ ((Y).reading (view h c A (s ∪ t) y)) =
          reading h c (lane (A := Box A t) c 1) (y.valid t)) := by
  obtain ⟨σ,l,r⟩ := split_lanes h c (Scope.pair A d) (naturalBits c (Box A (s ∪ t)))
  refine ⟨σ,?_,?_⟩
  · intro x sub
    apply l (x.valid (s ∪ t)) (x.valid s)
    intro a v w
    rw [← x.atBox_eq sub (show s ⊆ s ∪ t from Finset.subset_union_left)]
    exact (x.atBox s).left_rule (x.atBox t) d a v w
  intro y sub
  apply r (y.valid (s ∪ t)) (y.valid t)
  intro a v w
  rw [← y.atBox_eq sub (show t ⊆ s ∪ t from Finset.subset_union_right)]
  exact (y.atBox s).right_rule (y.atBox t) d a v w

theorem lane_tests {κ J : Type} (d : Disjoint s t) (x : κ → Name A) (y : J → Name A)
    (hx : ∀ i, (x i).support ⊆ s) (hy : ∀ j, (y j).support ⊆ t) :
    Sample.AllTests (Sum.elim (view h c A (s ∪ t) ∘ x) (view h c A (s ∪ t) ∘ y))
      (Sum.elim (fun i => sample h c (lane (A := Box A s) c 0) ((x i).valid s))
        (fun j => sample h c (lane (A := Box A t) c 1) ((y j).valid t))) := by
  obtain ⟨σ,l,r⟩ := lane_action h c A d
  apply Sample.action_tests σ
  rintro (i|j)
  · exact l (x i) (hx i)
  exact r (y j) (hy j)

#print axioms Name.atBox_eq
#print axioms lane_action
#print axioms lane_tests
end
end Graviterra.Scope
