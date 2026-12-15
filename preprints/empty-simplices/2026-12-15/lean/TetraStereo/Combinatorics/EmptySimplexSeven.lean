import TetraStereo.Combinatorics.EmptySimplexSevenBudget
import TetraStereo.Combinatorics.EmptySimplexRigidityReduction

/-!
# Odd equality is standard at seven

After opposite pairs are removed, an empty direction leaves at most seven
columns. Exact saturation would require at least nine. A nonsaturated row
exhausts the available slack and leaves at most five. The triangle
inequality for the six nonzero multiples of a row excludes that case too.
-/

namespace EmptySimplexRigidity

open EmptySimplexUpper Finset
open scoped Classical

variable {n : ℕ} {G : Fin n → Point 7}
local instance instEmptySimplexSevenPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem seven_abs : ∀ z : ZMod 7,
    ∑ a ∈ univ.erase 0, |swing (z*a)| ≤ 18 := by decide +kernel

private theorem seven_l1 (E : Finset (Fin n)) (f : Fin n → ZMod 7) :
    ∑ a ∈ univ.erase 0, |groupSwing E f a| ≤ (E.card : ℤ)*18 := by
  rw [← nsmul_eq_mul, ← sum_const]
  unfold groupSwing
  calc
    _ ≤ ∑ a ∈ univ.erase 0, ∑ i ∈ E, |swing (f i*a)| := by
      apply sum_le_sum
      intro a _
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum (fun i _ => seven_abs (f i))

private theorem seven_gap_abs (hn : n = 19) (H : Tall G 8)
    {e : Dir 7} (he : (bundle G e).card = 0) {a : ZMod 7} (ha : a ≠ 0) :
    gap G e a + 28*|balance G (row e a)| = 588 := by
  have eq : gap G e a = 441 - balance G (row e a)^2 := by
    rw [gap, he]
    norm_num
  rcases gap_empty hn H he ha with h|h
  · have hsq : balance G (row e a)^2 = 21^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with c|c <;> rw [c, h] <;> norm_num
  · have hsq : balance G (row e a)^2 = 7^2 := by push_cast at h; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with c|c <;> rw [c, h] <;> norm_num

private theorem seven_no_empty (hn : n = 19) (H : Tall G 8)
    (e : Dir 7) (he : (bundle G e).card = 0) : False := by
  obtain ⟨E, hsize, hh⟩ := reduction hn H
  obtain ⟨hu, hb⟩ := seven_budget hn H he
  have hnn : 0 ≤ U G e := U_nonneg hn H e
  have h₇ : E.card ≤ 7 := by omega
  have hl : 2352 ≤ U G e := by
    by_cases h : ∃ a : ZMod 7, a ≠ 0 ∧ gap G e a ≠ 0
    · obtain ⟨a,ha,hg⟩ := h
      exact U_lower hn H (by decide) he ha hg
    have hsharp (a : ZMod 7) (ha : a ≠ 0) :
        groupSwing E (fun i => coord e (G i)) a ^ 2 = (3 * (7 : ℤ)) ^ 2 := by
      have hz : gap G e a = 0 := not_not.mp (fun hg => h ⟨a, ha, hg⟩)
      rw [gap, he, hh] at hz
      norm_num only at hz
      linarith only [hz]
    have hp := sharp_projections (p := 7) (Or.inr (Or.inl rfl))
      (show E.card ≤ 9 by omega) (by omega)
      (fun i _ => coord_nonzero_of_empty (nonzero hn H) he i) hsharp
    omega
  have h₅ : E.card ≤ 5 := by omega
  have h1 := seven_l1 E (fun i => coord e (G i))
  have heq : (∑ a ∈ univ.erase 0,
      (gap G e a + 28 * |groupSwing E (fun i => coord e (G i)) a|)) =
      ∑ _a ∈ (univ.erase (0 : ZMod 7)), (588:ℤ) := by
    apply sum_congr rfl
    intro a ha
    rw [← hh]
    exact seven_gap_abs hn H he (mem_erase.mp ha).1
  rw [sum_add_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card, nsmul_eq_mul] at heq
  norm_num only at heq
  unfold U at hu
  omega

/-- No exceptional rank-two equality case exists at seven. -/
theorem seven_rigidity (G : Fin n → Point 7) (hn : n = 19) (H : Tall G 8) :
    Standard G :=
  seven_full hn H (seven_no_empty hn H)

assert_kernel_only seven_full
assert_kernel_only seven_budget
assert_kernel_only seven_rigidity

end EmptySimplexRigidity
