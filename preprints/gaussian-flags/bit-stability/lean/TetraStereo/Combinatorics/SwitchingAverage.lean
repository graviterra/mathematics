import TetraStereo.Combinatorics.FairBridgeAction

/-! # A relabeling fixing a sum can only increase total squared cost

The test summands live in one common flat. Their moved partner can be
outside it. A one-sided inequality suffices for the selector.
-/
namespace Graviterra.Switching
open GridMetric RankForcing RankForcing.Table SignedSelection Replication BorrowedBit
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {S : Rules} (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S
local notation "J" => Bits (Fin n)
local notation "α" => Equiv.Perm (Bits ι)

variable {K : Type} [Fintype K]

omit [Fintype K] in
lemma super_sum (P : Flag (termRank S)) (y : K → ι → ℝ) (s : Finset K) :
    ∑ j ∈ s, cross (G) P (schedule h u 1 (y j)) ≤
    cross (G) P (schedule h u 1 (∑ j ∈ s, y j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have z : schedule h u 1 0 = origin (G) := by
      rw [chart_eq]
      exact ((family h u).chartAt 1).zero
    rw [Finset.sum_empty,Finset.sum_empty,z,cross_origin]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,FairBridge.schedule_add]
    exact (add_le_add le_rfl ih).trans (cross_add _ _ _ _)

lemma dot (p : α) (x y : ι → ℝ) :
    cross (G) (schedule h u p x) (schedule h u p y) = ∑ i, x i * y i := by
  unfold schedule mixed
  rw [relabel_cross]
  simpa only [Finset.toList_toFinset] using
    linear_dot h u (Finset.nodup_toList (Finset.univ : Finset ι)) x y

theorem total_cost (x : ι → ℝ) (y : K → ι → ℝ) (p : α)
    (fix : schedule h u p (∑ j, y j) = schedule h u 1 (∑ j, y j)) :
    ∑ j, sq (G) (schedule h u 1 x) (schedule h u 1 (y j)) ≤
    ∑ j, sq (G) (schedule h u p x) (schedule h u 1 (y j)) := by
  have t := super_sum h u (schedule h u p x) y Finset.univ
  rw [← fix,dot] at t
  have e (r : α) (j : K) := sq_expansion (G) (schedule h u r x) (schedule h u 1 (y j))
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  apply sub_le_sub
  · simp only [schedule,mixed_energy,le_refl]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  simp_rw [dot]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_apply,Finset.mul_sum] using t

#print axioms super_sum
#print axioms total_cost
end
end Graviterra.Switching
