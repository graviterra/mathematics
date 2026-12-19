import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite estimates for coding nested partitions by equally sized bins.
Natural logarithms throughout. -/
namespace Graviterra.EqualBins
open Real
noncomputable section

/-- A contiguous cell meets all the bins from a/h through (a+l-1)/h.
The two ends together cost less than two additional whole bins. -/
theorem bin_count (a l h : ℕ) (hl : 0 < l) (hh : 0 < h) :
    ((a+l-1)/h + 1 - a/h)*h ≤ l+2*h := by
  have h₁ := Nat.div_mul_le_self (a+l-1) h
  have h₂ := Nat.mod_lt a hh
  have h₃ := Nat.mod_add_div a h
  rw [Nat.mul_comm h] at h₃
  rw [Nat.sub_mul,Nat.add_mul,one_mul]
  omega

theorem log_bins {u l h : ℝ} (hu : 0 < u) (hl : 0 < l) (hh : 0 < h)
    (bound : u*h ≤ l+2*h) :
    log u ≤ log 3 + max 0 (log l - log h) := by
  rcases le_total l h with a | a
  · have z : u ≤ 3 := (mul_le_mul_iff_left₀ hh).mp (by linarith)
    exact (Real.log_le_log hu z).trans (le_add_of_nonneg_right (le_max_left _ _))
  · have z : u ≤ 3*(l/h) := by
      apply (mul_le_mul_iff_left₀ hh).mp
      rw [mul_assoc,div_mul_cancel₀ _ hh.ne']
      linarith
    have g := Real.log_le_log hu z
    rw [log_mul (by norm_num) (by positivity), log_div hl.ne' hh.ne'] at g
    exact g.trans (by gcongr; exact le_max_right _ _)

/-- Combine the actual interval count and the logarithm. -/
theorem local_cost (a l h : ℕ) (hl : 0 < l) (hh : 0 < h) :
    log (↑((a+l-1)/h + 1 - a/h : ℕ)) ≤ log 3 + max 0 (log l - log h) := by
  have ht : a/h ≤ (a+l-1)/h := Nat.div_le_div_right (by omega)
  apply log_bins
  · exact_mod_cast (show 0 < ((a+l-1)/h + 1 - a/h) by omega)
  · positivity
  · positivity
  · exact_mod_cast bin_count a l h hl hh

/-- H(U|P) controls both conditional entropies when U has rounded-down
entropy. The parameter v bounds the expected absolute information fluctuation. -/
theorem variation {pu up h k v margin : ℝ}
    (forward : up ≤ log 3 + v) (chain : pu + k = up + h)
    (rounding : h-k ≤ margin) :
    up + pu ≤ 2*(log 3 + v) + margin := by linarith

/-- From the common refinement and a two-edge triangle bound. -/
theorem refinement {a b c d : ℝ} (p : a^2 ≤ c) (q : b^2 ≤ d) :
    (a+b)^2 ≤ 2*(c+d) := by nlinarith [sq_nonneg (a-b)]

/-- Exact rescaling of the normalized cut error. -/
theorem cut_error {m e L q r : ℝ} (hr : 0 < r)
    (ht : r^3 = e) (bound : m ≤ L*r + q/r^2) (hq : q ≤ e) :
    m ≤ (L+1)*r := by
  have b : q/r^2 ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ r^3 := hq.trans_eq ht.symm
      _ = _ := by ring
  linarith

end
end Graviterra.EqualBins
#print axioms Graviterra.EqualBins.local_cost
#print axioms Graviterra.EqualBins.variation
#print axioms Graviterra.EqualBins.refinement
#print axioms Graviterra.EqualBins.cut_error
