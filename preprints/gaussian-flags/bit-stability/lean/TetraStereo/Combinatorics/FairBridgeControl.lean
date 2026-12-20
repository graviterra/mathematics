import TetraStereo.Combinatorics.FairBridgeWire

/-! # A single explicit comparison for each sparse selector bound

The question switches exactly when all 4k control bits vanish. Both
readings use the same bit positions. An endpoint metric bound on these
specific gates suffices for the comparison on all positive wires.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section

abbrev Slots (k : ℕ) := Option (Fin (4*k))
def live (k : ℕ) : Slots k ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans
  ⟨Fin.val,Fin.val_injective⟩

def control (k : ℕ) (x : Bits (Slots k)) : Bits (Slots k)
  | none => if (fun i => x (some i)) = (fun _ => false) then !(x none) else x none
  | some i => x (some i)

theorem undo_control (k : ℕ) (x : Bits (Slots k)) : control k (control k x) = x := by
  funext i
  cases i with
  | some i => rfl
  | none =>
    change (if (fun i => x (some i)) = (fun _ => false) then !(control k x none)
      else control k x none) = _
    split <;> simp_all [control]

def switch (k : ℕ) : Equiv.Perm (Bits (Slots k)) :=
  ⟨control k,control k,undo_control k,undo_control k⟩

theorem switched (k : ℕ) :
    mismatch (answer (1 : Equiv.Perm (Bits (Slots k))) none) (answer (switch k) none) = 2 := by
  let e : Bits (Slots k) ≃ Bool × Bits (Fin (4*k)) :=
    Equiv.piOptionEquivProd (β := fun _ => Bool)
  let A := Finset.univ.filter fun x : Bits (Slots k) =>
    answer 1 none x ≠ answer (switch k) none x
  have u : A.map e.toEmbedding =
      (Finset.univ : Finset Bool) ×ˢ {(fun _ : Fin (4*k) => false)} := by
    ext x
    rw [Finset.mem_map_equiv]
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ,true_and]
    change x.1 ≠ (if x.2 = (fun _ => false) then !x.1 else x.1) ↔ _
    split <;> cases x.1 <;> simp_all
  change A.card = 2
  rw [← Finset.card_map e.toEmbedding,u,Finset.card_product]
  simp

theorem switch_rate (k : ℕ) :
    rate (answer (1 : Equiv.Perm (Bits (Slots k))) none) (answer (switch k) none) =
      1/(16:ℝ)^k := by
  rw [rate,switched]
  simp only [Bits,Slots,card_fun,card_option,card_fin,card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ,pow_mul,show (2:ℝ)^4 = 16 by norm_num]
  field_simp

variable {S : Rules} (h : Output S)
local notation "G" => realized S

def gap (k : ℕ) :=
  GridMetric.sq (G) (wire h (lifted (live k) 1) (live k none) true)
    (wire h (lifted (live k) (switch k)) (live k none) true)

def ControlBound : Prop := ∀ k : ℕ, 0 < k → (2:ℝ)^k * gap h k ≤ 256

theorem bounds_of_controls (b : ControlBound h) : SparseBounds h := by
  intro k hk
  refine ⟨_,_,_,_,_,wire_reads (live k) 1 none,wire_reads (live k) (switch k) none,
    (rate_pull _ _ _).trans (switch_rate k),?_⟩
  rw [dist,Real.sq_sqrt (cost_nonneg _ _ _)]
  exact b k hk

#print axioms undo_control
#print axioms switched
#print axioms switch_rate
#print axioms bounds_of_controls
end
end Graviterra.FairBridge
