import TetraStereo.Combinatorics.FairBridgeHolder

/-! # Schedules need only average error weighted by translated energy

Individual coordinates may be wrong everywhere. For schedules with
bounded translated energy, vanishing weighted mismatch still suffices.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

theorem weighted (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, w i * Real.sqrt (2*r i)) ≤
      Real.sqrt ((∑ i, w i) * ∑ i, w i * (2*r i)) := by
  refine Real.le_sqrt (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _)))
    (mul_nonneg (Finset.sum_nonneg (fun i _ => hw i))
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (mul_nonneg (by norm_num) (hr i))))) |>.mpr ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (mul_nonneg (by norm_num) (hr i)))
  intro i _
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (hr i))]
  ring

variable {S : Rules} [DecidableEq ι] (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S

theorem schedule_weighted (sel : SharpSelectorCost h) (p q : Equiv.Perm (Bits ι))
    (x : ι → ℝ) (b : ℝ) (hx : ∀ i, 0 ≤ x i + b) :
    sq (G) (schedule h u p x) (schedule h u q x) ≤
      1024 * Real.sqrt ((∑ i, (x i + b)^2) *
        ∑ i, (x i + b)^2 * (2 * rate (answer p i) (answer q i))) := by
  rw [← chart_shift h u p q x x b]
  let w := fun i => x i + b
  let r := fun i => rate (answer p i) (answer q i)
  have n (i) : 0 ≤ r i := by unfold r rate;positivity
  refine (paired_cost h u u (lifted u p) (lifted u q) w w hx hx).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weighted (fun i => w i ^ 2) r (fun i => sq_nonneg _) n) (by norm_num : (0:ℝ) ≤ 1024))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have z : sq (G) (wire h (lifted u p) (u i) true) (wire h (lifted u q) (u i) true) ≤
      1024 * Real.sqrt (2 * r i) := by
    have : ‹DecidableEq ι› = Classical.typeDecidableEq ι := Subsingleton.elim _ _
    subst_vars
    exact wire_holder u h sel p q i i
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,← pow_two]
  exact (mul_le_mul_of_nonneg_left z (sq_nonneg (w i))).trans (le_of_eq (by ring))

#print axioms weighted
#print axioms schedule_weighted
end
end Graviterra.FairBridge
