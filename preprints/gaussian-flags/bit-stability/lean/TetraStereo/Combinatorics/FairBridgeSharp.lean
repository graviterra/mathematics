import TetraStereo.Combinatorics.FairBridgeTwo

/-! # A stronger selector estimate improves all bit comparisons

Only a single controlled swap at each scale enters the hypothesis.
The estimates apply to the actual bit flags on the selected table.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

def SharpSelectorCost : Prop :=
  ∀ {k : ℕ}, 0 < k → SelectorBudget h k (8/(2:ℝ)^(2*k))

theorem sharp_gap (sel : SharpSelectorCost h) {k : ℕ} (hk : 0 < k) :
    gap h k ≤ 128/(2:ℝ)^(2*k) :=
  (gap_budget h (sel hk)).trans (le_of_eq (by ring))

theorem sharp_sparse (sel : SharpSelectorCost h) : SparseBounds h := by
  apply bounds_of_controls
  intro k hk
  rw [mul_comm]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp
  exact (sharp_gap h sel hk).trans
    ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 128) (by positivity : (0:ℝ) < 2^k)
      (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 2*k))).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

theorem sharp_bound (sel : SharpSelectorCost h) {k : ℕ} (hk : 0 < k)
    {s : Finset ℕ} {f g : Cube s → Bool} {l m : Label} (a : Reads l f) (b : Reads m g)
    (small : rate f g ≤ 2/(16:ℝ)^k) :
    dist h l m ^ 2 ≤ 512/(2:ℝ)^(2*k) := by
  obtain ⟨_,_,_,_,_,u,v,e,d⟩ := single_gate h k
  have hr : (2:ℝ) ≤ 16^k := by
    exact (show (2:ℝ) ≤ 16^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hk)
  have w := compare h a b u v (by rw [e];exact one_div_le_one_div_of_le (by norm_num) hr)
    (by rw [e,← mul_div_assoc,mul_one];exact small)
  rw [d] at w
  refine (pow_le_pow_left₀ (show 0 ≤ dist h l m from Real.sqrt_nonneg _) w 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (nonneg h k)]
  exact (mul_le_mul_of_nonneg_left (sharp_gap h sel hk) (by norm_num : (0:ℝ) ≤ 2^2)).trans
    (le_of_eq (by ring))

variable {X : Type} [Fintype X] (u : X ↪ ℕ)
theorem sharp_wire (h : Output S) (sel : SharpSelectorCost h) {k : ℕ} (hk : 0 < k)
    (p q : Equiv.Perm (Bits X)) (i j : X)
    (small : rate (answer p i) (answer q j) ≤ 2/(16:ℝ)^k) :
    sq (G) (wire h (lifted u p) (u i) true)
      (wire h (lifted u q) (u j) true) ≤ 512/(2:ℝ)^(2*k) := by
  have r := sharp_bound h sel hk (wire_reads u p i) (wire_reads u q j)
    ((rate_pull _ _ (chart u)).le.trans small)
  rw [dist,Real.sq_sqrt (cost_nonneg _ _ _)] at r
  exact r

#print axioms sharp_gap
#print axioms sharp_sparse
#print axioms sharp_bound
#print axioms sharp_wire
end
end Graviterra.FairBridge
