import TetraStereo.Combinatorics.UniversalErasureLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # A clock for every deleted prime, with finite deletions proved sparse -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

abbrev Keys (S : Set ℕ) := {p : ℕ // p.Prime ∧ p ∈ S}

theorem periods_finite (S : Set ℕ) (x : ℝ) :
    {p : Keys S | log p.val ≤ x}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (exp x)
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn (finite_Iic n)
  intro p h
  have l : (p.val : ℝ) ≤ exp x := (log_le_iff_le_exp (by exact_mod_cast p.property.1.pos)).mp h
  exact le_of_lt (by exact_mod_cast l.trans_lt hn : p.val < n)

def primes (S : Set ℕ) : Clocks (Keys S) where
  time p := log p.val
  lower p := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    exact le_trans (by linarith only [h] : (1:ℝ)/2 ≤ log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast p.property.1.two_le))
  seen x := (periods_finite S x).toFinset
  mem p x := Set.Finite.mem_toFinset _

theorem finite_density {S : Set ℕ} (h : S.Finite) :
    Tendsto (primes S).density atTop (𝓝 0) := by
  have lim : Tendsto (fun x : ℝ => exp (x/2) / x) atTop atTop := by
    have q := (Real.tendsto_exp_div_pow_atTop 1).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    apply (q.atTop_div_const (by norm_num : (0:ℝ) < 2)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
    change exp (x/2)/(x/2)^1/2 = exp (x/2)/x
    field_simp
  have bound (x) : (primes S).count x ≤ (h.toFinset.card : ℝ) := by
    have b : ((primes S).seen x).card ≤ h.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun p => p.val)
      · exact fun p _ => h.mem_toFinset.mpr p.property.2
      exact Subtype.val_injective.injOn
    unfold Clocks.count
    exact_mod_cast b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (h.toFinset.card : ℝ))).div_atTop lim)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
    have nn := (primes S).count_nonneg x
    unfold Clocks.density
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  rw [Clocks.density,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound x) p.le) (exp_pos _).le

theorem remove_two {G : ℝ → ℝ → ℝ} {A R : ℝ → ℝ} (base : Law G A)
    (bal : ∀ᶠ L in atTop, Balance (fun r => G L r - (primes {2}).loss L r) (R L))
    {δ : ℝ} (hd : 0 < δ) (sep : ∀ᶠ L in atTop, A L ∈ Icc δ (1-δ)) :
    Tendsto (fun L => R L - A L) atTop (𝓝 0) :=
  ((primes {2}).sparse_iff base bal hd sep).mpr (finite_density (finite_singleton _))

end
assert_kernel_only periods_finite
assert_kernel_only finite_density
assert_kernel_only remove_two
end TetraStereo.Combinatorics.Universal.Erasure
