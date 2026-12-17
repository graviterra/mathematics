import TetraStereo.Combinatorics.GeoPairMask

/-!
# Weighted point, line and plane covers for a pair of facet masks
-/
namespace Zakharov.Pair
open Family Cover Finset

def slope (ts : List Ticket) := (ts.map fun t => if t.d = 2 then t.mul else 0).sum

theorem cost_step (ts : List Ticket) (h : ℕ) (hg : ts.all Ticket.good) :
    cost (21+h) ts = cost 21 ts + slope ts * h := by
  induction ts with
  | nil => simp [cost,slope]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hg
    have hd : t.d ≤ 2 := (of_decide_eq_true hg.1).2
    have inc : t.cost (21+h) = t.cost 21 + (if t.d = 2 then t.mul else 0) * h := by
      rcases (show t.d = 0 ∨ t.d = 1 ∨ t.d = 2 by omega) with e|e|e <;>
        simp [Ticket.cost,Ticket.cap,e,mul_add]
    have eq := ih hg.2
    unfold cost slope at *
    simp only [List.map_cons,List.sum_cons,inc,eq,add_mul]
    omega

def EmptyEdge (m l : ℕ) :=
  ∀ x y : Fin 4, x.val + y.val = 3 → allowed m l x y 0 = false

instance (m l : ℕ) : Decidable (EmptyEdge m l) := by unfold EmptyEdge; infer_instance

def valid (m l k : ℕ) (ts : List Ticket) : Bool :=
  ts.all Ticket.good && decide (0 < k ∧ cost 21 ts ≤ 42*k ∧ slope ts ≤ k) &&
    decide (∀ x y z : Fin 4, x.val + y.val + z.val ≤ 3 → allowed m l x y z = true →
      k ≤ weight ![(x.val : ℤ),(y.val : ℤ),(z.val : ℤ)] ts)

def Certified (m l : ℕ) := EmptyEdge m l ∨ ∃ k ts, valid m l k ts = true

theorem small {m l : ℕ} (cert : Certified m l) (ex : ¬ EmptyEdge m l)
    {n : ℕ} {f : Family 5 n} {B : Base f 3}
    (three : L 3 ≤ 9) (hn : L 5 < n) (x y z : Fin n → Fin 4)
    (p : Pulls B (fun i => ![((x i).val : ℤ),(y i).val,(z i).val]))
    (hs : ∀ i, (x i).val+(y i).val+(z i).val ≤ 3 ∧ allowed m l (x i) (y i) (z i)) :
    False := by
  obtain ⟨k,ts,h⟩ := cert.resolve_left ex
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hg,hk,hc,hsl⟩,hw⟩ := h
  let r := L 4 - 21
  have lo : 42 + r < n := by
    have h₁ := edel
    have h₂ : 2 * L 4 ≤ L 5 := dimension_step 4
    unfold r
    omega
  have le : L 4 ≤ 21+r := by unfold r; omega
  apply (Nat.mul_lt_mul_of_pos_right lo hk).not_ge
  calc
    n*k = ∑ _i : Fin n, k := by simp
    _ ≤ ∑ i, weight ![((x i).val : ℤ),(y i).val,(z i).val] ts :=
      sum_le_sum fun i _ => hw _ _ _ (hs i).1 (hs i).2
    _ ≤ cost (21+r) ts := Cover.total p three le ts hg
    _ = cost 21 ts + slope ts * r := cost_step ts r hg
    _ ≤ 42*k + k*r := Nat.add_le_add hc (Nat.mul_le_mul_right r hsl)
    _ = _ := by ring

assert_kernel_only small
end Zakharov.Pair
