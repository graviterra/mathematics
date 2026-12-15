import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import TetraStereo.KernelOnly

/-!
# Sharp rank-two lower constructions

A nonzero row misses at most one projective direction. Every active
opposite pair contributes p to the sum of the standard representatives.
The odd construction saves a direction by appending a zero-sum triple.
-/

namespace EmptySimplexLower

open Finset

variable {p a b : ℕ} [Fact p.Prime]

private def dot (x y : ZMod p) (v : ZMod p × ZMod p) : ZMod p :=
  x * v.1 + y * v.2

/-- Infinity followed by the first b finite slopes. -/
def directions (p b : ℕ) : Fin (b+1) → ZMod p × ZMod p :=
  Fin.cons (0,1) (fun i : Fin b => (1, i.val))

private theorem one_zero (hb : b ≤ p) {x y : ZMod p} (hne : x ≠ 0 ∨ y ≠ 0)
    {i j : Fin (b+1)} (hi : dot x y (directions p b i) = 0)
    (hj : dot x y (directions p b j) = 0) : i = j := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · simp [directions, dot] at hi hj
    simp [hi] at hj
    exact False.elim (hne.elim (fun h => h hj) (fun h => h hi))
  · simp [directions, dot] at hi hj
    simp [hj] at hi
    exact False.elim (hne.elim (fun h => h hi) (fun h => h hj))
  · rename_i i j
    simp [directions, dot] at hi hj
    have hy : y ≠ 0 := by
      intro h
      simp [h] at hi
      exact hne.elim (fun hx => hx hi) (fun hy => hy h)
    have e : (i.val : ZMod p) = (j.val : ZMod p) :=
      mul_left_cancel₀ hy (add_left_cancel (hi.trans hj.symm))
    have ev := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hb),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hb)] at ev
    exact congrArg Fin.succ (Fin.ext ev)

private theorem opposite (x : ZMod p) :
    x.val + (-x).val = if x = 0 then 0 else p := by
  rw [ZMod.neg_val]
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx, Nat.add_sub_of_le x.val_lt.le]

/-- The two halves are the chosen representatives and their exact negatives. -/
def pairs (p b : ℕ) : Fin ((b+1)+(b+1)) → ZMod p × ZMod p :=
  Fin.append (directions p b) (fun i => (-(directions p b i).1, -(directions p b i).2))

private theorem pairs_zero (x y : ZMod p) :
    (∑ i, dot x y (pairs p b i)) = 0 := by
  rw [Fin.sum_univ_add]
  simp only [pairs, Fin.append_left, Fin.append_right]
  rw [← sum_add_distrib]
  exact sum_eq_zero fun i _ => by simp only [dot, mul_neg, ← neg_add, add_neg_cancel]

private theorem pairs_height (hb : b ≤ p) (x y : ZMod p) (hne : x ≠ 0 ∨ y ≠ 0) :
    b * p ≤ ∑ i, (dot x y (pairs p b i)).val := by
  let zero (i : Fin (b+1)) := dot x y (directions p b i) = 0
  have hz : (univ.filter zero).card ≤ 1 := by
    apply card_le_one_iff.mpr
    exact fun {_ _} hi hj => one_zero hb hne (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hc := card_filter_add_card_filter_not (s := univ) zero
  rw [card_univ, Fintype.card_fin] at hc
  have le : b ≤ (univ.filter fun i => ¬zero i).card := by omega
  rw [Fin.sum_univ_add]
  simp only [pairs, Fin.append_left, Fin.append_right]
  rw [← sum_add_distrib]
  calc
    _ ≤ (univ.filter fun i => ¬zero i).card * p := Nat.mul_le_mul_right _ le
    _ = ∑ i ∈ univ.filter (fun i => ¬zero i), p := by simp
    _ = ∑ i, ((dot x y (directions p b i)).val +
        (dot x y (-(directions p b i).1, -(directions p b i).2)).val) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [dot, mul_neg, ← neg_add, opposite, zero]
      exact ite_not _ _ _

private def triple (p : ℕ) : Fin 3 → ZMod p × ZMod p :=
  ![(1,0), (0,1), (-1,-1)]

private theorem triple_zero (x y : ZMod p) :
    (∑ i, dot x y (triple p i)) = 0 := by
  rw [Fin.sum_univ_three]
  simp [triple, dot, add_assoc, add_comm]

private theorem triple_height (x y : ZMod p) (hne : x ≠ 0 ∨ y ≠ 0) :
    p ≤ ∑ i, (dot x y (triple p i)).val := by
  rw [Fin.sum_univ_three]
  simp [triple, dot]
  by_cases h : x + y = 0
  · have hx : x ≠ 0 := by
      intro hx
      have hy : y = 0 := by simpa [hx] using h
      exact hne.elim (fun e => e hx) (fun e => e hy)
    have hy : y = -x := eq_neg_of_add_eq_zero_right h
    have hh := opposite x
    rw [if_neg hx, ← hy] at hh
    omega
  · have hh := opposite (x+y)
    rw [if_neg h, neg_add] at hh
    have := ZMod.val_add_le x y
    omega

/-- Every prime p ≥ a admits 2a+2 rank-two columns with height at least a. -/
theorem even (_ha : 2 ≤ a) (h : a ≤ p) :
    ∃ G : Fin (2*a+2) → ZMod p × ZMod p,
      (∀ x y, x ≠ 0 ∨ y ≠ 0 → a*p ≤ ∑ i, (x * (G i).1 + y * (G i).2).val) ∧
      (∀ x y, (∑ i, (x * (G i).1 + y * (G i).2)) = 0) := by
  rw [show 2*a+2 = (a+1)+(a+1) by omega]
  exact ⟨pairs p a, pairs_height h, pairs_zero⟩

/-- Every prime p ≥ a−1 admits 2a+3 rank-two columns with height at least a. -/
theorem odd (ha : 2 ≤ a) (h : a ≤ p+1) :
    ∃ G : Fin (2*a+3) → ZMod p × ZMod p,
      (∀ x y, x ≠ 0 ∨ y ≠ 0 → a*p ≤ ∑ i, (x * (G i).1 + y * (G i).2).val) ∧
      (∀ x y, (∑ i, (x * (G i).1 + y * (G i).2)) = 0) := by
  let b := a-1
  have hb : b ≤ p := by omega
  rw [show 2*a+3 = ((b+1)+(b+1))+3 by omega]
  refine ⟨Fin.append (pairs p b) (triple p), ?_, ?_⟩
  · intro x y hne
    change a*p ≤ ∑ i, (dot x y (Fin.append (pairs p b) (triple p) i)).val
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    calc
      _ = b*p + p := by rw [show a = b+1 by omega, Nat.succ_mul]
      _ ≤ _ := Nat.add_le_add (pairs_height hb x y hne) (triple_height x y hne)
  · intro x y
    change (∑ i, dot x y (Fin.append (pairs p b) (triple p) i)) = 0
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, pairs_zero, triple_zero, add_zero]

assert_kernel_only even
assert_kernel_only odd

end EmptySimplexLower
