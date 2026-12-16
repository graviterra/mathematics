import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive rational lattice formulas and their dual readings

A rate is a lattice expression in sums of coordinates divided by one
common positive integer. Repeated leaves allow arbitrary positive
integer multiplicities. The reading uses multiplication and reverses
the lattice operations. Its Lipschitz bound counts the leaves.
-/
namespace TetraStereo.Combinatorics.Inverse
open Set
noncomputable section

inductive Form (I : Type)
  | var (i : I)
  | add (a b : Form I)
  | lo (a b : Form I)
  | hi (a b : Form I)

variable {I : Type}

def Cube (z : I → ℝ) : Prop := ∀ i, 0 ≤ z i ∧ z i ≤ 1

namespace Form

def weight (r : I → ℝ) : Form I → ℝ
  | .var i => r i
  | .add a b => a.weight r + b.weight r
  | .lo a b => min (a.weight r) (b.weight r)
  | .hi a b => max (a.weight r) (b.weight r)

def val (z : I → ℝ) : Form I → ℝ
  | .var i => z i
  | .add a b => a.val z * b.val z
  | .lo a b => max (a.val z) (b.val z)
  | .hi a b => min (a.val z) (b.val z)

def leaves : Form I → ℕ
  | .var _ => 1
  | .add a b | .lo a b | .hi a b => a.leaves + b.leaves

variable (a : Form I)

theorem pos {r : I → ℝ} (hr : ∀ i, 0 < r i) : 0 < a.weight r := by
  induction a with
  | var i => exact hr i
  | add a b ha hb => exact add_pos ha hb
  | lo a b ha hb => exact lt_min ha hb
  | hi a b ha _ => exact lt_of_lt_of_le ha (le_max_left _ _)

theorem val_zero : a.val 0 = 0 := by
  induction a <;> simp_all [val]

theorem continuous_val : Continuous fun z => a.val z := by
  induction a with
  | var i => exact continuous_apply i
  | add a b ha hb => exact ha.mul hb
  | lo a b ha hb => exact ha.max hb
  | hi a b ha hb => exact ha.min hb

theorem range {z : I → ℝ} (hz : Cube z) : 0 ≤ a.val z ∧ a.val z ≤ 1 := by
  induction a with
  | var i => exact hz i
  | add a b ha hb =>
    exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  | lo a b ha hb => exact ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩
  | hi a b ha hb => exact ⟨le_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩

theorem mono {z w : I → ℝ} (hz : Cube z) (hw : Cube w) (le : ∀ i, z i ≤ w i) :
    a.val z ≤ a.val w := by
  induction a with
  | var i => exact le i
  | add a b ha hb => exact mul_le_mul ha hb (b.range hz).1 (a.range hw).1
  | lo a b ha hb => exact max_le_max ha hb
  | hi a b ha hb => exact min_le_min ha hb

theorem dual {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (r : I → ℝ) :
    a.val (fun i => t ^ r i) = t ^ a.weight r := by
  induction a with
  | var i => rfl
  | add a b ha hb => rw [val,weight,ha,hb,Real.rpow_add ht]
  | lo a b ha hb =>
    rw [val,weight,ha,hb]
    rcases le_total (a.weight r) (b.weight r) with h | h
    · rw [min_eq_left h,max_eq_left (Real.rpow_le_rpow_of_exponent_ge ht ht' h)]
    · rw [min_eq_right h,max_eq_right (Real.rpow_le_rpow_of_exponent_ge ht ht' h)]
  | hi a b ha hb =>
    rw [val,weight,ha,hb]
    rcases le_total (a.weight r) (b.weight r) with h | h
    · rw [max_eq_right h,min_eq_right (Real.rpow_le_rpow_of_exponent_ge ht ht' h)]
    · rw [max_eq_left h,min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht ht' h)]

theorem product_gap {a b c d : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  calc
    _ = |(a-c)*b+c*(b-d)| := by ring_nf
    _ ≤ |(a-c)*b| + |c*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
        (mul_le_of_le_one_left (abs_nonneg _) hc.2)

theorem power_gap (d : ℕ) {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x^d-y^d| ≤ (d:ℝ)*|x-y| := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (product_gap hx ⟨pow_nonneg hy.1 _,pow_le_one₀ hy.1 hy.2⟩).trans
      (add_le_add ih le_rfl)

theorem gap [Fintype I] {z w : I → ℝ} (hz : Cube z) (hw : Cube w) :
    |a.val z - a.val w| ≤ (a.leaves:ℝ)*dist z w := by
  induction a with
  | var i =>
    rw [leaves,Nat.cast_one,one_mul,val,val,← Real.dist_eq]
    exact dist_le_pi_dist z w i
  | add a b ha hb =>
    rw [val,val,leaves,Nat.cast_add,add_mul]
    exact (product_gap (b.range hz) (a.range hw)).trans (add_le_add ha hb)
  | lo a b ha hb =>
    rw [val,val,leaves,Nat.cast_add,add_mul]
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      ((max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))).trans (add_le_add ha hb))
  | hi a b ha hb =>
    rw [val,val,leaves,Nat.cast_add,add_mul]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      ((max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))).trans (add_le_add ha hb))

end Form
assert_kernel_only Form.gap
assert_kernel_only Form.dual
assert_kernel_only Form.continuous_val
assert_kernel_only Form.mono
end
end TetraStereo.Combinatorics.Inverse
