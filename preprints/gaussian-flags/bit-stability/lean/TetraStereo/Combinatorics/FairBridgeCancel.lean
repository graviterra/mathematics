import TetraStereo.Combinatorics.FairBridgeAction
import TetraStereo.Combinatorics.FairBridgeSplit

/-! # Cancellation on the original, unpadded cube

With the borrowed pool discarded, both control flags together equal
one copy of the data bit plus the full cube. A common shift removes
exactly that full cube.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit RankForcing RankForcing.Table
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

theorem plus_compare (A B C D : Flag (termRank S)) :
    sq (G) (plus (G) A B) (plus (G) C D) ≤ 2 * sq (G) A C + 2 * sq (G) B D := by
  apply (via _ _ (plus (G) C B)).trans
  have x := nonexpanding (G) A C B
  have y := nonexpanding (G) D B C
  have swap (X Y : Flag (termRank S)) : plus (G) X Y = plus (G) Y X :=
    by rw [← coneSum,← coneSum]; exact (cone (G)).sum_comm _ _
  rw [swap D C,swap B C,sq_symm _ D B] at y
  exact add_le_add (mul_le_mul_of_nonneg_left x (by norm_num))
    (mul_le_mul_of_nonneg_left y (by norm_num))

theorem cancel_budget (k : ℕ) {δ : ℝ} (u : Slots k ↪ ℕ)
    (cost : ∀ b, sq (G) (schedule h u 1 (indicator (bank k b) none))
      (schedule h u (switch k) (indicator (bank k b) none)) ≤ δ) :
    sq (G) (wire h (lifted u 1) (u none) true)
      (wire h (lifted u (switch k)) (u none) true) ≤ 4*δ := by
  rw [← schedule_single,← schedule_single]
  change sq (G) (schedule h u 1 (pin k)) (schedule h u (switch k) (pin k)) ≤ _
  rw [← chart_shift h u 1 (switch k) (pin k) (pin k) 1,← bank_sum,
      schedule_add,schedule_add]
  refine (plus_compare _ _ _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (cost false) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (cost true) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact le_of_eq (by ring)

theorem cancel (k : ℕ) (u : Slots k ↪ ℕ)
    (cost : ∀ b, sq (G) (schedule h u 1 (indicator (bank k b) none))
      (schedule h u (switch k) (indicator (bank k b) none)) ≤ 24/(2:ℝ)^k) :
    sq (G) (wire h (lifted u 1) (u none) true)
      (wire h (lifted u (switch k)) (u none) true) ≤ 96/(2:ℝ)^k := by
  exact (cancel_budget h k u cost).trans (le_of_eq (by ring))

#print axioms plus_compare
#print axioms cancel_budget
#print axioms cancel
end
end Graviterra.FairBridge
