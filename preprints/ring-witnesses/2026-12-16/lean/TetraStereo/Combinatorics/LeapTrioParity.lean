import TetraStereo.Combinatorics.UniversalRecoverPooled
import Mathlib.Algebra.BigOperators.Fin

/-! # The common parity term at ticks five and 119 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
open Finset Defect
variable {w : ZMod 210 → Bool} {x : ℕ → Bool} {p : ℕ}

def imbalance (w : ZMod 210 → Bool) : ℕ := (counts w 2 0 - counts w 2 1) + (counts w 2 1 - counts w 2 0)

theorem parity_sum (w : ZMod 210 → Bool) :
    counts w 2 0 + counts w 2 1 = upCount w := by
  simpa only [Fin.sum_univ_two] using sum_counts w (by decide : 2 ∣ 210)

theorem parity (w : ZMod 210 → Bool) :
    2 * mom w 2 = (upCount w)^2 + (imbalance w)^2 ∧
    imbalance w % 2 = upCount w % 2 := by
  rw [mom,Fin.sum_univ_two,← parity_sum,imbalance]
  generalize counts w 2 0 = a
  generalize counts w 2 1 = b
  constructor
  · rcases le_total a b with l|l
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.sub_eq_zero_of_le (by omega : a ≤ a+k),Nat.add_sub_cancel_left]
      ring
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.sub_eq_zero_of_le (by omega : b ≤ b+k),Nat.add_sub_cancel_left]
    ring
  omega

theorem parity_bound (src : PrimeWord 210 p x) (loss : Close x w 29) :
    if p = 2 then 76 ≤ imbalance w else imbalance w ≤ 29 := by
  have con := (constraints src.2.1 src.2.2 loss).2.2
  have h := parity_sum w
  have m := parity_sum (added (register 210 x) w)
  have l := extra (register 210 x) w (0 : Fin 2)
  have r := extra (register 210 x) w (1 : Fin 2)
  rw [imbalance]
  split
  next eq =>
    subst p
    rw [counts_same src.2.1 src.2.2] at l r
    have k : weight 2 x = 1 := by have := src.2.2.2; omega
    have ks := parity_sum (register 210 x)
    have e := weight_repeat src.2.2 105
    change weight 210 x = 105 * weight 2 x at e
    rw [upCount_register,e] at ks
    rw [counts_same src.2.1 src.2.2,counts_same src.2.1 src.2.2,k] at ks
    rw [k] at con
    split_ifs at ks l r <;> omega
  next ne =>
    rw [counts_cross (by decide : Nat.Prime 2) src.1 (by decide) src.2.1 (Ne.symm ne) src.2.2] at l r
    have hp := prime_210 src.1 src.2.1
    simp at hp
    rcases hp with rfl|rfl|rfl|rfl <;> norm_num at con l r <;> omega

private theorem change_scale (w : ZMod 210 → Bool) (s t : ℕ) (a b : ZMod 210)
    (inv : a*b = 1) (eq : (t : ZMod 210) * a = s) : spread w s = spread w t := by
  let perm : ZMod 210 ≃ ZMod 210 := {
    toFun := (a * ·)
    invFun := (b * ·)
    left_inv := fun d => by dsimp only; rw [← mul_assoc,mul_comm b,inv,one_mul]
    right_inv := fun d => by dsimp only; rw [← mul_assoc,inv,one_mul]
  }
  unfold spread
  refine Fintype.sum_equiv perm _ _ (fun d => ?_)
  have k : (t : ZMod 210)*perm d = s*d := by
    change (t : ZMod 210)*(a*d) = _
    rw [← mul_assoc,eq]
  rw [k]

theorem contrast (w : ZMod 210 → Bool) :
    2*traffic w 5 + 10*mom w 5 = traffic w 1 + 4*mom w 2 ∧
    2*traffic w 119 + 14*mom w 7 = traffic w 1 + 4*mom w 2 := by
  have f := balance w 4
  have s := balance w 118
  norm_num only [Nat.reduceAdd] at f s
  rw [spread_four] at f
  rw [change_scale w 118 2 59 89 (by decide) (by decide),
      change_scale w 119 7 17 173 (by decide) (by decide)] at s
  have a := spread_mom w (by decide : 2 ∣ 210)
  have b := spread_mom w (by decide : 5 ∣ 210)
  have c := spread_mom w (by decide : 7 ∣ 210)
  rw [traffic_one]
  norm_num at a b c
  omega

assert_kernel_only parity
assert_kernel_only parity_bound
assert_kernel_only contrast
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
