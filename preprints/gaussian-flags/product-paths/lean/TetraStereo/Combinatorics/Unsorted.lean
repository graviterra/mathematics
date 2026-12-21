import TetraStereo.Combinatorics.LossGridPath
import TetraStereo.Combinatorics.GridUniformPaths
import TetraStereo.Combinatorics.PositiveSchedules
import Mathlib.Data.Fin.Tuple.Sort

/-! # Exact schedule of a binary path with unordered loss times

Sorting the coefficients requires the same permutation on the digits.
To compare signed readings, first translate the two schedules by one
common constant. Matching coordinates then attain the entire energy
in the nonnegative cross-moment bound.
-/
namespace Graviterra.LossGrid
open CubeAdapt GridMetric SignedSelection SignedOrbit BorrowedBit
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S)
local notation "E" => realized S

section
variable {ι : Type} [Fintype ι] (u : ι ↪ ℕ) (p q : Equiv.Perm (Bits ι)) (s : Equiv.Perm ι)
  (match_bit : ∀ z i, p.symm z i = q.symm z (s i))
include match_bit

private theorem diagonal_entry (i : ι) :
    entry h (lifted u p) (lifted u q) (u i) (u (s i)) = 1 := by
  have e (z : World) : (lifted u p).val.symm z (u i) =
      (lifted u q).val.symm z (u (s i)) := by
    change (lifted u p.symm).val z (u i) = (lifted u q.symm).val z (u (s i))
    rw [lifted_at,lifted_at,match_bit]
  have d : rename (lifted u p) (mark (u i) true 0) =
      rename (lifted u q) (mark (u (s i)) true 0) := by
    refine Label.ext rfl rfl (Setoid.ext fun a b => ?_)
    change (lifted u p).val.symm a (u i) = (lifted u p).val.symm b (u i) ↔
      (lifted u q).val.symm a (u (s i)) = (lifted u q).val.symm b (u (s i))
    rw [e,e]
  have w : wire h (lifted u p) (u i) true = wire h (lifted u q) (u (s i)) true := by
    unfold wire
    rw [d]
  rw [entry,w,cross_self,wire_energy]

variable [DecidableEq ι]

private theorem sorted_positive (x : ι → ℝ) (pos : ∀ i, 0 ≤ x i) :
    schedule h u p (x ∘ s) = schedule h u q x := by
  let f := lifted u p
  let g := lifted u q
  have t : (∑ i, (x (s i))^2) ≤
      cross (E) (mixed h u f (x ∘ s)) (mixed h u g x) := by
    refine le_trans ?_ (mixed_lower h u u f g (x ∘ s) x (fun i => pos (s i)) pos)
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => x (s i) * x j * entry h f g (u i) (u j))
      (fun j _ => mul_nonneg (mul_nonneg (pos _) (pos _)) (entry_nonneg _ _ _ _ _))
      (Finset.mem_univ (s i)))
    have v : entry h f g (u i) (u (s i)) = 1 := diagonal_entry h u p q s match_bit i
    simp only [v,mul_one,pow_two,le_refl]
  have e : (∑ i, (x (s i))^2) = ∑ i, (x i)^2 := Equiv.sum_comp s (fun i => (x i)^2)
  apply (sq_sep (E) _ _).mp
  refine le_antisymm ?_ (cost_nonneg _ _ _)
  change sq (E) (mixed h u f (x ∘ s)) (mixed h u g x) ≤ 0
  rw [sq_expansion,mixed_energy,mixed_energy]
  simp only [Function.comp_apply]
  linarith only [t,e]

theorem schedule_reorder (x : ι → ℝ) :
    schedule h u p (x ∘ s) = schedule h u q x := by
  obtain ⟨a,ha⟩ := (Set.finite_range x).bddBelow
  have pos (i : ι) : 0 ≤ x i + -a := by
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (ha (Set.mem_range_self i))
  apply (sq_sep (E) _ _).mp
  rw [← chart_shift h u p q (x ∘ s) x (-a)]
  apply (sq_sep (E) _ _).mpr
  exact sorted_positive h u p q s match_bit (fun i => x i + -a) pos
end

variable {A : Type} {n : ℕ}

/-- Digit at sorted position i is the original digit s i. -/
def arrange (e : A ≃ Word n) (s : Equiv.Perm (Fin n)) : A ≃ Word n :=
  e.trans (Equiv.arrowCongr s.symm (Equiv.refl Bool))

theorem cuts_arrange (e : A ≃ Word n) (x : Fin n → ℝ) (s : Equiv.Perm (Fin n)) :
    cuts e x = cuts (arrange e s) (x ∘ s) := by
  funext a
  apply Setoid.ext
  intro z w
  refine ⟨fun d i hi => d (s i) hi,fun d j hj => ?_⟩
  obtain ⟨i,rfl⟩ := s.surjective j
  exact d i hj

def decreasing (x : Fin n → ℝ) := Tuple.sort (fun i => OrderDual.toDual (x i))

theorem decreasing_anti (x : Fin n → ℝ) : Antitone (x ∘ decreasing x) :=
  Tuple.monotone_sort (fun i => OrderDual.toDual (x i))

theorem unsorted_times (e : A ≃ Word n) (x : Fin n → ℝ) :
    (times (cuts e x) : Fin n → ℝ) = x ∘ decreasing x := by
  rw [cuts_arrange e x (decreasing x),exact_times _ _ (decreasing_anti x)]

theorem unsorted_bound (e : A ≃ Word n) (x : Fin n → ℝ) {M : ℝ}
    (bound : ∀ i, |x i| ≤ M) (i : Fin n) : |times (cuts e x) i| ≤ M := by
  rw [unsorted_times]
  exact bound _

theorem unsorted_value (u : Fin n ↪ ℕ) (e : Word n ≃ Word n) (x : Fin n → ℝ) :
    pathValue h u (Equiv.refl _) (path e x) = schedule h u e.symm x := by
  let s := decreasing x
  let f := arrange e s
  have ad : ∀ a, Adapted f (cuts e x a) := by
    rw [cuts_arrange e x s]
    exact sorted f _ (decreasing_anti x)
  rw [path_eval h u _ _ ((path e x).reads ad),unsorted_times]
  change onCube h u f.symm ((standardFlat h u).read (x ∘ s)) = _
  rw [← chart_eq]
  exact schedule_reorder h u f.symm e.symm s (fun _ _ => rfl) x

#print axioms schedule_reorder
#print axioms cuts_arrange
#print axioms unsorted_times
#print axioms unsorted_bound
#print axioms unsorted_value
end
end Graviterra.LossGrid
