import TetraStereo.Engine.RingRotorRefSharpNodes
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Positivity

/-!
# Interlaced binomial grids

Odd minus even is the forward difference of order 2r−1.  Thus the first
nonzero moment difference is a factorial independent of the grid origin.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Sharp.Grid

open Finset fwdDiff

def node (t b i : ℕ) : ℝ := (t : ℝ) + ((2*i+b : ℕ) : ℝ)

def weight (r b i : ℕ) : ℝ := ((2*r-1).choose (2*i+b) : ℝ)

def raw (r t b j : ℕ) : ℝ := ∑ i ∈ range r, weight r b i * (node t b i)^j

private theorem pairs (r : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2*r), f i = ∑ i ∈ range r, (f (2*i) + f (2*i+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ _ r, add_assoc]

theorem difference (r t j : ℕ) (hr : 1 ≤ r) :
    raw r t 1 j - raw r t 0 j =
      Δ_[(1:ℝ)]^[2*r-1] (fun x : ℝ => x^j) t := by
  rw [fwdDiff_iter_eq_sum_shift, show 2*r-1+1=2*r by omega, pairs, raw, raw,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have even : (-1 : ℤ)^(2*r-1-(2*i+1)) = 1 := by
    rw [show 2*r-1-(2*i+1) = 2*(r-i-1) by omega, pow_mul]
    norm_num
  have odd : (-1 : ℤ)^(2*r-1-2*i) = -1 := by
    rw [show 2*r-1-2*i = 2*r-1-(2*i+1)+1 by omega, pow_succ, even, one_mul]
  simp only [even, odd, one_mul, neg_mul, zsmul_eq_mul, Int.cast_neg, Int.cast_natCast,
    nsmul_eq_mul, mul_one, weight, node, Nat.add_zero]
  ring

theorem lower (r t j : ℕ) (hr : 1 ≤ r) (hj : j < 2*r-1) :
    raw r t 0 j = raw r t 1 j := by
  have e := difference r t j hr
  rw [fwdDiff_iter_pow_eq_zero_of_lt hj, Pi.zero_apply] at e
  exact (sub_eq_zero.mp e).symm

theorem top (r t : ℕ) (hr : 1 ≤ r) :
    raw r t 1 (2*r-1) - raw r t 0 (2*r-1) = ((2*r-1).factorial : ℝ) := by
  rw [difference r t _ hr, fwdDiff_iter_eq_factorial]
  simp

def denom (r : ℕ) : ℝ := ∑ i ∈ range r, weight r 0 i

theorem weight_pos {r b i : ℕ} (hb : b ≤ 1) (hi : i ∈ range r) : 0 < weight r b i := by
  unfold weight
  have h := mem_range.mp hi
  exact_mod_cast Nat.choose_pos (show 2*i+b ≤ 2*r-1 by omega)

theorem denom_pos (r : ℕ) (hr : 1 ≤ r) : 0 < denom r :=
  sum_pos (fun i hi => weight_pos (by decide) hi) ⟨0,mem_range.mpr hr⟩

theorem total (r b : ℕ) (hr : 1 ≤ r) (hb : b ≤ 1) :
    ∑ i ∈ range r, weight r b i = denom r := by
  rcases Nat.eq_zero_or_pos b with e|e
  · rw [e]; rfl
  · rw [show b = 1 by omega]
    simpa only [raw, pow_zero, mul_one, denom] using (lower r 1 0 hr (by omega)).symm

assert_kernel_only difference
assert_kernel_only lower
assert_kernel_only top
assert_kernel_only weight_pos
assert_kernel_only denom_pos
assert_kernel_only total

end TetraStereo.Engine.RingSaddle.Passage.Sharp.Grid
end
