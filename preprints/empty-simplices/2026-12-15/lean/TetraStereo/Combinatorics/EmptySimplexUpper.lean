import TetraStereo.Combinatorics.EmptySimplexUpperHeights

/-!
# The sharp upper prime obstructions in rank two

The support and moment estimates use the lower height inequality on every nonzero
row. They even hold without assuming that each row has sum zero in the field.
-/
namespace EmptySimplexUpper
open Finset
variable {p n a : ℕ} [Fact p.Prime]

/-- Per-direction contribution to the difference of the two moment bounds. -/
def cost (p m : ℕ) : ℤ := oddWeight m * ((p : ℤ)-2) - 3 * (3-(m : ℤ))^2

theorem second_moment (G : Fin n → Point p) (hn : n = 2*a+3) (H : Tall G a)
    (hg : ∀ i, G i ≠ 0) :
    (∑ d, cost p (bundle G d).card) ≤ 0 := by
  have lo := balance_lower G hg
  have hi := balance_upper hn H
  have hp : 2 ≤ (p : ℤ) := by have := (Fact.out : p.Prime).two_le; omega
  have pos : 0 < (p : ℤ)^2*(p-1) :=
    mul_pos (pow_pos (show 0 < (p : ℤ) by omega) _) (by omega)
  unfold cost
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sub_nonpos]
  apply le_of_mul_le_mul_right _ pos
  convert le_trans lo (mul_le_mul_of_nonneg_left hi (show (0 : ℤ) ≤ 3 by decide)) using 1 <;> ring_nf

/-- Sum an affine minorant over the projective line. -/
private theorem sum_minorant (G : Fin n → Point p) (hn : n = 2*a+3) (H : Tall G a)
    (hg : ∀ i, G i ≠ 0) (b c e : ℤ) (hb : 0 ≤ b)
    (minor : ∀ m : ℕ, m ≤ 3 → c*((m : ℤ)-2) - e ≤ b * cost p m) :
    c*((n : ℤ) - 2*(p+1)) ≤ e*(p+1) := by
  have h : (∑ d, (c*(((bundle G d).card : ℤ)-2) - e)) ≤ 0 := by
    calc
      _ ≤ ∑ d, b * cost p (bundle G d).card :=
        sum_le_sum (fun d _ ↦ minor _ (bundle_le hn H d))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_nonpos_of_nonneg_of_nonpos hb (second_moment G hn H hg)
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, direction_count, sum_const, sum_const,
    card_univ, Fintype.card_option, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  linarith

omit [Fact p.Prime] in
private theorem large_minorant (hp : 11 ≤ (p : ℤ)) (m : ℕ) (hm : m ≤ 3) :
    (p+1 : ℤ)*((m : ℤ)-2) - 3 ≤ 1 * cost p m := by
  have split : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases split with rfl | rfl | rfl | rfl <;> simp [cost, oddWeight] <;> linarith

omit [Fact p.Prime] in
private theorem small_minorant (hp : (p : ℤ) ≤ 11) (m : ℕ) (hm : m ≤ 3) :
    (p+25 : ℤ)*((m : ℤ)-2) - (31-2*p) ≤ 3 * cost p m := by
  have split : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases split with rfl | rfl | rfl | rfl <;> simp [cost, oddWeight] <;> linarith

/-- No rank-two height-a system of length 2a+2 exists over a prime p below a. -/
theorem even_bound (G : Fin n → ZMod p × ZMod p) (hn : n = 2*a+2)
    (H : ∀ x y : ZMod p, x ≠ 0 ∨ y ≠ 0 →
      a*p ≤ ∑ i, (x * (G i).1 + y * (G i).2).val) : a ≤ p := by
  have h : (n : ℤ) ≤ 2 * ((p : ℤ) + 1) := by
    rw [← direction_count G]
    calc
      _ ≤ ∑ _d : Dir p, (2 : ℤ) := by
        apply sum_le_sum
        intro d _
        have := bundle_le (G := G) hn H d
        omega
      _ = _ := by simp [Dir, Fintype.card_option, ZMod.card, mul_comm]
  omega

/-- No rank-two height-a system of length 2a+3 exists over a prime p below a−1. -/
theorem odd_bound (G : Fin n → ZMod p × ZMod p) (hn : n = 2*a+3)
    (H : ∀ x y : ZMod p, x ≠ 0 ∨ y ≠ 0 →
      a*p ≤ ∑ i, (x * (G i).1 + y * (G i).2).val) : a ≤ p+1 := by
  by_contra bad
  have low : 5 ≤ (n : ℤ) - 2*(p+1) := by omega
  have hg (i : Fin n) : G i ≠ 0 := by
    intro hi
    have := zero_column (G := G) hn H i hi
    omega
  by_cases hp : 11 ≤ (p : ℤ)
  · have h := sum_minorant G hn H hg 1 (p+1) 3 (by decide) (large_minorant hp)
    have h' := mul_le_mul_of_nonneg_left low (show 0 ≤ (p+1 : ℤ) by omega)
    linarith
  · have h := sum_minorant G hn H hg 3 (p+25) (31-2*p) (by decide)
      (small_minorant (by omega))
    have h' := mul_le_mul_of_nonneg_left low (show 0 ≤ (p+25 : ℤ) by omega)
    linarith [sq_nonneg ((p : ℤ)-6)]

assert_kernel_only second_moment
assert_kernel_only even_bound
assert_kernel_only odd_bound
end EmptySimplexUpper
