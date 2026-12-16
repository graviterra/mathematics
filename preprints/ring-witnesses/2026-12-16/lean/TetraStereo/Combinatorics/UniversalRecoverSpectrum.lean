import TetraStereo.Combinatorics.UniversalRecoverFourier
import Mathlib.GroupTheory.OrderOfElement

/-! # Exactly the Fourier energies by additive order survive aggregation -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- Frequencies of order r are indistinguishable in this statistic. -/
noncomputable def energy (w : ZMod n → Bool) (r : ℕ) : ℂ :=
  ∑ k, if addOrderOf k = r then power w k else 0

theorem divisor_sum (w : ZMod n → Bool) {t : ℕ} (ht : 0 < t) :
    (n : ℂ)^2 - 2 * (unfoldCounts (traffic w) t : ℂ) =
      ∑ r ∈ range (t+1), if r ∣ t then energy w r else 0 := by
  rw [traffic_fourier]
  conv_rhs => rw [← sum_filter]
  unfold energy
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have eq : (t : ZMod n)*k = 0 ↔ addOrderOf k ∣ t := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul]
  by_cases h : addOrderOf k ∣ t
  · have lt := Nat.lt_succ_of_le (Nat.le_of_dvd ht h)
    simp [eq,h,lt]
  simp [eq,h]

/-- Recover each spectral band by subtracting its proper divisors. -/
theorem peel (w : ZMod n → Bool) {t : ℕ} (ht : 0 < t) :
    energy w t = (n : ℂ)^2 - 2 * (unfoldCounts (traffic w) t : ℂ) -
      ∑ r ∈ range t, if r ∣ t then energy w r else 0 := by
  rw [divisor_sum w ht,sum_range_succ,if_pos (dvd_refl t),add_sub_cancel_left]

theorem same_energy (h : traffic w = traffic v) : energy w = energy v := by
  funext t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 0
    · subst t
      simp [energy, (addOrderOf_pos _).ne']
    rw [peel w (Nat.pos_of_ne_zero ht),peel v (Nat.pos_of_ne_zero ht),h]
    congr 1
    apply sum_congr rfl
    intro r hr
    rw [ih r (mem_range.mp hr)]

theorem spectrum_iff : traffic w = traffic v ↔ energy w = energy v := by
  refine ⟨same_energy,fun h => traffic_iff.mpr ?_⟩
  funext t
  by_cases ht : t = 0
  · subst t; rw [spread_zero,spread_zero]
  have a := divisor_sum w (Nat.pos_of_ne_zero ht)
  rw [h,← divisor_sum v (Nat.pos_of_ne_zero ht),read_spread,read_spread] at a
  have b := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (sub_right_inj.mp a)
  exact_mod_cast b

assert_kernel_only divisor_sum
assert_kernel_only peel
assert_kernel_only same_energy
assert_kernel_only spectrum_iff
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
