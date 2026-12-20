import TetraStereo.Combinatorics.FairBridgeAction

/-! # Each half of the control bank absorbs the controlled switch

After the first controlled swap the second relabelling cannot change
any active answer. This gives two isometric sides of the comparison.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S
variable {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι ↪ ℕ)

def SelectorBudget (k : ℕ) (δ : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι ↪ ℕ)
    (c : Fin (2*k) ↪ ι) (a b : ι), a ≠ b → ∀ (ha : ∀ i, c i ≠ a) (hb : ∀ i, c i ≠ b)
    (pool : Bits (Fin (2*k)) ↪ ι), pool (fun _ => false) = b → (∀ i, pool i ≠ a) →
    (∀ i j, pool i ≠ c j) →
    sq (realized S) (schedule h u 1 (indicator c a))
      (schedule h u (swapIf c a b ha hb) (indicator c a)) ≤ δ

theorem edge_budget {k : ℕ} {δ : ℝ} (sel : SelectorBudget h k δ) (c : Fin (2*k) ↪ ι)
    (a b : ι) (ab : a ≠ b) (ha : ∀ i, c i ≠ a) (hb : ∀ i, c i ≠ b)
    (pool : Bits (Fin (2*k)) ↪ ι) (z : pool (fun _ => false) = b)
    (e : ∀ i, pool i ≠ a) (m : ∀ i j, pool i ≠ c j) (p : Equiv.Perm (Bits ι))
    (cfix : ∀ y j, p.symm y (c j) = y (c j))
    (bfix : ∀ y, p.symm y b = y b)
    (afix : ∀ y, ¬(∀ j, y (c j) = false) → p.symm y a = y a) :
    sq (G) (schedule h u 1 (indicator c a)) (schedule h u p (indicator c a)) ≤
      4*δ := by
  let w := swapIf c a b ha hb
  let x := indicator c a
  have eq : schedule h u (p*w) x = schedule h u w x := by
    apply same_answers h u _ _ _ (by intro i;unfold x indicator;split <;> norm_num)
    intro i hi y
    change swapOn c a b (p.symm y) i = swapOn c a b y i
    have mem : i = a ∨ i ∈ Set.range c := by
      by_contra no
      exact hi (if_neg no)
    rcases mem with rfl | ⟨j,rfl⟩
    · simp only [swapOn,cfix,Equiv.swap_apply_left]
      split
      · exact bfix _
      exact afix y (by assumption)
    rw [swapOn_controls c _ _ ha hb,swapOn_controls c _ _ ha hb,cfix]
  have w1 := sel u c a b ab ha hb pool z e m
  have w2 := translated h u p 1 w x x
  rw [mul_one,eq] at w2
  apply (via _ _ (schedule h u w x)).trans
  rw [w2]
  change sq (G) (schedule h u 1 x) (schedule h u w x) ≤ _ at w1
  refine (add_le_add (mul_le_mul_of_nonneg_left w1 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left w1 (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact le_of_eq (by ring)

theorem edge {k : ℕ} (hk : 0 < k) (sel : SelectorCost h) (c : Fin (2*k) ↪ ι)
    (a b : ι) (ab : a ≠ b) (ha : ∀ i, c i ≠ a) (hb : ∀ i, c i ≠ b)
    (pool : Bits (Fin (2*k)) ↪ ι) (z : pool (fun _ => false) = b)
    (e : ∀ i, pool i ≠ a) (m : ∀ i j, pool i ≠ c j) (p : Equiv.Perm (Bits ι))
    (cfix : ∀ y j, p.symm y (c j) = y (c j))
    (bfix : ∀ y, p.symm y b = y b)
    (afix : ∀ y, ¬(∀ j, y (c j) = false) → p.symm y a = y a) :
    sq (G) (schedule h u 1 (indicator c a)) (schedule h u p (indicator c a)) ≤
      24/(2:ℝ)^k := by
  exact (edge_budget h u (δ := 6/(2:ℝ)^k) (k := k) (sel hk) c a b ab ha hb pool z e m p
    cfix bfix afix).trans (le_of_eq (by ring))

#print axioms edge_budget
#print axioms edge
end
end Graviterra.FairBridge
