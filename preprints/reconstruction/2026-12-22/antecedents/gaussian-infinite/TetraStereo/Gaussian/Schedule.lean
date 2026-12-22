import Mathlib.Order.Monotone.Basic

/-!
# Alternating blocks with quartic endpoints

Start a new block at each successive fourth power, beginning at two.
Membership in an odd block can be tested by a bounded search.
-/

namespace Gaussian.Schedule

private def cut : ℕ → ℕ
  | 0 => 2
  | k + 1 => cut k ^ 4

private theorem lower (k : ℕ) : k + 2 ≤ cut k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h : cut k < cut k ^ 4 := by
      simpa only [Nat.pow_one] using
        Nat.pow_lt_pow_right (a := cut k) (by omega) (show 1 < 4 by decide)
    rw [cut]
    omega

private theorem mono : Monotone cut :=
  monotone_nat_of_le_succ fun k => Nat.le_self_pow (by decide : 4 ≠ 0) (cut k)

/-- One schedule contains arbitrarily late runs of each Boolean value. -/
theorem runs : ∃ useB : ℕ → Bool, ∀ b : Bool, ∀ m : ℕ, ∃ n ≥ m, 2 ≤ n ∧
    ∀ i : ℕ, n ≤ i → i < n ^ 4 → useB i = b := by
  refine ⟨fun i => decide (∃ j ≤ i, cut j ≤ i ∧ i < cut (j + 1) ∧ j % 2 = 1), ?_⟩
  intro b m
  obtain ⟨k, hkm, hk⟩ : ∃ k ≥ m, (k % 2 = 1 ↔ b = true) := by
    cases b
    · exact ⟨2 * m, by omega, by simp⟩
    · exact ⟨2 * m + 1, by omega, by simp⟩
  have h := lower k
  refine ⟨cut k, by omega, by omega, ?_⟩
  intro i hlo hhi
  change i < cut (k + 1) at hhi
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← hk]
  constructor
  · rintro ⟨j, _, hj, hj', odd⟩
    have hjk : j = k := by
      rcases lt_trichotomy j k with hlt | heq | hgt
      · exact False.elim (hj'.not_ge ((mono hlt).trans hlo))
      · exact heq
      · exact False.elim (hhi.not_ge ((mono hgt).trans hj))
    exact hjk ▸ odd
  · exact fun odd => ⟨k, by omega, hlo, hhi, odd⟩

#print axioms runs

end Gaussian.Schedule
