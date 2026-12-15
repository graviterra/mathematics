import TetraStereo.Combinatorics.EmptySimplexRigidity

/-!
# Finite energy gaps at five and seven

Scale one entry to 1. There are at most 49 choices for the two remaining
scalars. The finite energy inequalities below use kernel reduction.
-/

namespace EmptySimplexRigidity

open EmptySimplexUpper Finset

variable {p n : ℕ} [Fact p.Prime]

local instance instEmptySimplexSevenEnergyPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instEmptySimplexSevenEnergyPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem two7 : ∀ b : ZMod 7, b ≠ 0 → 1+b ≠ 0 →
    112 ≤ ∑ x : ZMod 7, (swing x + swing (b*x))^2 := by decide +kernel

private theorem three5 : ∀ b c : ZMod 5, b ≠ 0 → c ≠ 0 →
    1+b ≠ 0 → 1+c ≠ 0 → b+c ≠ 0 →
    100 ≤ ∑ x : ZMod 5, (swing x + (swing (b*x) + swing (c*x)))^2 := by decide +kernel

private theorem three7 : ∀ b c : ZMod 7, b ≠ 0 → c ≠ 0 →
    1+b ≠ 0 → 1+c ≠ 0 → b+c ≠ 0 →
    182 ≤ ∑ x : ZMod 7, (swing x + (swing (b*x) + swing (c*x)))^2 := by decide +kernel

private theorem no_factor_zero {G : Fin n → Point p} {d : Dir p}
    (ho : ¬ Opposite G d) (i j : Fin n) (hi : i ∈ bundle G d) (hj : j ∈ bundle G d)
    (hij : i ≠ j) : factor (G i) + factor (G j) ≠ 0 := by
  intro he
  apply ho
  refine ⟨i, hi, j, hj, hij, ?_⟩
  have linear (r : Point p) : read r (G i) + read r (G j) = 0 := by
    rw [read_factor, read_factor, (mem_filter.mp hi).2, (mem_filter.mp hj).2,
      ← add_mul, he, zero_mul]
  exact Prod.ext (by simpa [EmptySimplexUpper.read] using linear (1,0))
    (by simpa [EmptySimplexUpper.read] using linear (0,1))

private theorem no_opp_three (G : Fin n → Point p) (hg : ∀ i, G i ≠ 0) (d : Dir p)
    (hm : (bundle G d).card = 3) (ho : ¬ Opposite G d) (R : ℤ)
    (h : ∀ b c : ZMod p, b ≠ 0 → c ≠ 0 → 1+b ≠ 0 → 1+c ≠ 0 → b+c ≠ 0 →
      R ≤ ∑ x : ZMod p, (swing x + (swing (b*x) + swing (c*x)))^2) :
    R ≤ ∑ x, groupSwing (bundle G d) (fun i => factor (G i)) x ^ 2 := by
  obtain ⟨i,j,k,hij,hik,hjk,ht⟩ := card_eq_three.mp hm
  have hi := factor_ne (hg i)
  have hj := factor_ne (hg j)
  have hk := factor_ne (hg k)
  have h₁ := no_factor_zero ho i j (by simp [ht]) (by simp [ht]) hij
  have h₂ := no_factor_zero ho i k (by simp [ht]) (by simp [ht]) hik
  have h₃ := no_factor_zero ho j k (by simp [ht]) (by simp [ht]) hjk
  have hh := h (factor (G j) * (factor (G i))⁻¹) (factor (G k) * (factor (G i))⁻¹)
    (mul_ne_zero hj (inv_ne_zero hi)) (mul_ne_zero hk (inv_ne_zero hi))
    (by rw [← mul_inv_cancel₀ hi, ← add_mul]; exact mul_ne_zero h₁ (inv_ne_zero hi))
    (by rw [← mul_inv_cancel₀ hi, ← add_mul]; exact mul_ne_zero h₂ (inv_ne_zero hi))
    (by rw [← add_mul]; exact mul_ne_zero h₃ (inv_ne_zero hi))
  rw [← scale_equiv _ (inv_ne_zero hi)
    (fun x => groupSwing (bundle G d) (fun i => factor (G i)) x ^ 2)]
  simpa [ht, groupSwing, hij, hik, hjk, ← mul_assoc, hi] using hh

theorem no_opp_five (G : Fin n → Point 5) (hg : ∀ i, G i ≠ 0) (d : Dir 5)
    (hm : (bundle G d).card = 3) (ho : ¬ Opposite G d) :
    1200 ≤ (5 : ℤ) * (3 * ∑ x, groupSwing (bundle G d) (fun i => factor (G i)) x ^ 2 -
      oddWeight (bundle G d).card * ((5:ℤ)*(5-1)*(5-2))) := by
  have h := no_opp_three G hg d hm ho 100 three5
  rw [hm, show oddWeight 3 = 1 by decide]
  linarith

theorem no_opp_seven (G : Fin n → Point 7) (hg : ∀ i, G i ≠ 0) (d : Dir 7)
    (hm : (bundle G d).card = 2 ∨ (bundle G d).card = 3) (ho : ¬ Opposite G d) :
    2352 ≤ (7 : ℤ) * (3 * ∑ x, groupSwing (bundle G d) (fun i => factor (G i)) x ^ 2 -
      oddWeight (bundle G d).card * ((7:ℤ)*(7-1)*(7-2))) := by
  rcases hm with h₂|h₃
  · obtain ⟨i,j,hij,ht⟩ := card_eq_two.mp h₂
    have hi := factor_ne (hg i)
    have hj := factor_ne (hg j)
    have h₁ := no_factor_zero ho i j (by simp [ht]) (by simp [ht]) hij
    have hh := two7 (factor (G j) * (factor (G i))⁻¹) (mul_ne_zero hj (inv_ne_zero hi))
      (by rw [← mul_inv_cancel₀ hi, ← add_mul]; exact mul_ne_zero h₁ (inv_ne_zero hi))
    have h : 112 ≤ ∑ x, groupSwing (bundle G d) (fun i => factor (G i)) x ^ 2 := by
      rw [← scale_equiv _ (inv_ne_zero hi)
        (fun x => groupSwing (bundle G d) (fun i => factor (G i)) x ^ 2)]
      simpa [ht, groupSwing, hij, ← mul_assoc, hi] using hh
    rw [h₂, show oddWeight 2 = 0 by decide]
    linarith
  · have h := no_opp_three G hg d h₃ ho 182 three7
    rw [h₃, show oddWeight 3 = 1 by decide]
    linarith

assert_kernel_only no_opp_five
assert_kernel_only no_opp_seven

end EmptySimplexRigidity
