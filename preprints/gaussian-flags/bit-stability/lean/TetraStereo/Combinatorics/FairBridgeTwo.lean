import TetraStereo.Combinatorics.FairBridgeCancel
import TetraStereo.Combinatorics.FairBridgeEdge
import TetraStereo.Combinatorics.FairBridgePool
import TetraStereo.Combinatorics.FairBridgeCriterion

/-! # Two-control comparison from one selector estimate

For a fixed k, the auxiliary pool has one bit per control value.
The estimated edges live in the large cube. The two half-schedules
and the shift live on exactly the original 4k+1 bits.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

abbrev Aux (k : ℕ) := Bits (Fin (2*k))

theorem half_budget {k : ℕ} {δ : ℝ} (sel : SelectorBudget h k δ)
    (u : (Slots k ⊕ Aux k) ↪ ℕ) (b : Bool) :
    let v := (left (Aux k)).trans u
    sq (G) (schedule h v 1 (indicator (bank k b) none))
      (schedule h v (switch k) (indicator (bank k b) none)) ≤ 4*δ := by
  dsimp only
  rw [← drop_pool u h,← drop_pool u h,extend_id]
  apply edge_budget h u sel _ _ (Sum.inr (fun _ => false)) (by intro e;cases e)
    (fun j e => by cases e) (fun j e => by cases e) (right (Slots k))
    rfl (fun i e => by cases e) (fun i j e => by cases e)
  · intro y j
    rfl
  · intro y
    rfl
  intro y hy
  exact unarmed k b (y ∘ Sum.inl) hy

theorem gap_budget {k : ℕ} {δ : ℝ} (sel : SelectorBudget h k δ) :
    gap h k ≤ 16*δ := by
  let u : (Slots k ⊕ Aux k) ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans
    ⟨Fin.val,Fin.val_injective⟩
  let v := (left (Aux k)).trans u
  have small := cancel_budget h k v (half_budget h sel u)
  obtain ⟨_,_,_,_,_,a,b,r,d⟩ := single_gate h k
  have eq := same_rate h a b (wire_reads v 1 none) (wire_reads v (switch k) none)
    (r.trans ((rate_pull _ _ _).trans (switch_rate k)).symm)
  rw [d] at eq
  have e := congrArg (fun x : ℝ => x^2) eq
  dsimp only [dist] at e
  rw [Real.sq_sqrt (nonneg h k),Real.sq_sqrt (cost_nonneg _ _ _)] at e
  exact e.trans_le (small.trans (le_of_eq (by ring)))

theorem half_switch {k : ℕ} (hk : 0 < k) (sel : SelectorCost h)
    (u : (Slots k ⊕ Aux k) ↪ ℕ) (b : Bool) :
    let v := (left (Aux k)).trans u
    sq (G) (schedule h v 1 (indicator (bank k b) none))
      (schedule h v (switch k) (indicator (bank k b) none)) ≤ 24/(2:ℝ)^k := by
  exact (half_budget h (k := k) (δ := 6/(2:ℝ)^k) (sel hk) u b).trans (le_of_eq (by ring))

theorem selector_gap (sel : SelectorCost h) {k : ℕ} (hk : 0 < k) :
    gap h k ≤ 96/(2:ℝ)^k := by
  exact (gap_budget h (k := k) (δ := 6/(2:ℝ)^k) (sel hk)).trans (le_of_eq (by ring))

theorem selector_sparse (sel : SelectorCost h) : SparseBounds h := by
  apply bounds_of_controls
  intro k hk
  rw [mul_comm]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp
  exact (selector_gap h sel hk).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

#print axioms half_budget
#print axioms gap_budget
#print axioms half_switch
#print axioms selector_gap
#print axioms selector_sparse
end
end Graviterra.FairBridge
