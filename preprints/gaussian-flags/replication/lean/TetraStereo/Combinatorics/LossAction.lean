import TetraStereo.Combinatorics.SampleDiagram
import TetraStereo.Combinatorics.SampleAction
import TetraStereo.Combinatorics.LossMotionDisjoint

/-! # The full alphabet group acts on a simultaneous rank diagram

The action uses one permutation per stage, chosen before any path.
Changing the digit code at the destination does not change any test.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix GridMetric SignedSelection RankForcing Passage
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S) {A : Type} [Fintype A]
    (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "Y" => Family.series (universeOf h)

def alphabetAction : Equiv.Perm A →* Term.rankPermutations (Y).target :=
  (Sample.action h).comp
    { toFun := fun f => motion c u f
      map_one' := funext (motion_one (A := A) c u)
      map_mul' := fun f g => funext (motion_mul c u f g) }

variable [Nonempty A] (f : Equiv.Perm A)

theorem move_path {P Q : ℝ → Setoid A} (p : Path P) (q : Path Q)
    (e : ∀ t x y, (P t).r x y ↔ (Q t).r (f x) (f y)) :
    act (alphabetAction h c u f) (reading h c u p) = reading h c u q := by
  have z : Sample.turn h (motion c u f) (sample h c u p) = recode h c u f p :=
    Sample.stage_ext h fun k => (recode_stage h c u f p k).symm
  exact (Sample.action_read h (motion c u f) (sample h c u p)).trans
    ((congrArg (Y).reading z).trans (recode_reading h c u f p q e))

theorem alphabet_ranks {ι : Type} {P Q : ι → ℝ → Setoid A}
    (p : ∀ i, Path (P i)) (q : ∀ i, Path (Q i))
    (e : ∀ i t x y, (P i t).r x y ↔ (Q i t).r (f x) (f y)) :
    Sample.SameRanks (fun i => sample h c u (p i)) (fun i => sample h c u (q i)) :=
  Sample.from_action (alphabetAction h c u f) fun i =>
    move_path h c u f (p i) (q i) (e i)

theorem two_alphabet_ranks {B ι J : Type} [Fintype B] [Nonempty B]
    (d : Clock) (v : ∀ k, Fin (d.width k (card B)) ↪ ℕ)
    (g : Equiv.Perm B) (dis : ∀ k, Disjoint (Finset.univ.map (u k)) (Finset.univ.map (v k)))
    {P Q : ι → ℝ → Setoid A} {R T : J → ℝ → Setoid B}
    (p : ∀ i, Path (P i)) (q : ∀ i, Path (Q i))
    (r : ∀ j, Path (R j)) (t : ∀ j, Path (T j))
    (a : ∀ i z x y, (P i z).r x y ↔ (Q i z).r (f x) (f y))
    (b : ∀ j z x y, (R j z).r x y ↔ (T j z).r (g x) (g y)) :
    Sample.SameRanks
      (Sum.elim (fun i => sample h c u (p i)) (fun j => sample h d v (r j)))
      (Sum.elim (fun i => sample h c u (q i)) (fun j => sample h d v (t j))) := by
  let σ := fun k => motion c u f k * motion d v g k
  apply Sample.from_action (Sample.action h σ)
  rintro (i|j)
  · have z : Sample.turn h σ (sample h c u (p i)) = recode h c u f (p i) :=
      Sample.stage_ext h fun k => ((joint_motion h c d u v f g k (dis k)).1 (p i)).symm
    exact (Sample.action_read h σ _).trans
      ((congrArg (Y).reading z).trans (recode_reading h c u f (p i) (q i) (a i)))
  have z : Sample.turn h σ (sample h d v (r j)) = recode h d v g (r j) :=
    Sample.stage_ext h fun k => ((joint_motion h c d u v f g k (dis k)).2 (r j)).symm
  exact (Sample.action_read h σ _).trans
    ((congrArg (Y).reading z).trans (recode_reading h d v g (r j) (t j) (b j)))

#print axioms alphabetAction
#print axioms move_path
#print axioms alphabet_ranks
#print axioms two_alphabet_ranks
end
end Graviterra.LossGrid
