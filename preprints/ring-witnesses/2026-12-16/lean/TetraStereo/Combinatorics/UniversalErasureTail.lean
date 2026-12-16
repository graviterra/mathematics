import TetraStereo.Combinatorics.UniversalErasureClocks
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Uniform disappearance of higher returns of erased clocks

Every term here has return number j + 2. Only periods up to L/2
and indices below 2L can contribute, since every period is at least
one half. All bounds include full memory.
-/

namespace TetraStereo.Combinatorics.Universal.Erasure.Clocks
open Filter Set Real
open scoped Topology
noncomputable section

variable {ι : Type} (C : Clocks ι)

def tail (L r : ℝ) : ℝ :=
  L^2 / exp (L/2) * ∑ i ∈ C.seen (L/2), ∑ j ∈ Finset.range ⌊2*L⌋₊,
    r^(j+1) * max (L / C.time i - (j+2:ℕ)) 0

theorem tail_cutoff (L r : ℝ) (i : ι) (j : ℕ)
    (h : i ∉ C.seen (L/2) ∨ j ∉ Finset.range ⌊2*L⌋₊) :
    r^(j+1) * max (L / C.time i - (j+2:ℕ)) 0 = 0 := by
  suffices L / C.time i ≤ (↑(j+2:ℕ) : ℝ) by
    rw [max_eq_right (sub_nonpos.mpr this), mul_zero]
  by_contra! b
  have a := (lt_div_iff₀ (C.pos i)).mp b
  push_cast at a
  have j0 : (0:ℝ) ≤ j := by positivity
  rcases h with m|m
  · apply m
    rw [C.mem]
    nlinarith only [a,mul_nonneg j0 (C.pos i).le]
  apply m
  rw [Finset.mem_range]
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  push_cast
  nlinarith only [a,mul_le_mul_of_nonneg_left (C.lower i) (show (0:ℝ) ≤ (j:ℝ)+2 by positivity)]

/-- The finite expression includes every nonzero higher return. -/
theorem tail_extend (L r : ℝ) :
    C.tail L r = L^2 / exp (L/2) * ∑' i : ι, ∑' j : ℕ,
      r^(j+1) * max (L / C.time i - (j+2:ℕ)) 0 := by
  unfold tail
  rw [tsum_eq_sum (s := C.seen (L/2))]
  · exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
      (tsum_eq_sum (s := Finset.range ⌊2*L⌋₊)
        (fun j h => C.tail_cutoff L r i j (.inr h))).symm)
  intro i h
  simp only [fun j => C.tail_cutoff L r i j (.inl h),tsum_zero]

theorem tail_nonneg (L r : ℝ) (hr : 0 ≤ r) : 0 ≤ C.tail L r := by
  unfold tail
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (pow_nonneg hr _) (le_max_right _ _)

theorem tail_bound {L r : ℝ} (h : 0 ≤ L) (hr : r ∈ Icc (0:ℝ) 1) :
    C.tail L r ≤ 512 * C.density (L/2) * ((L/4)^3 * exp (-(L/4))) := by
  have bound (i : ι) (j : ℕ) :
      r^(j+1) * max (L / C.time i - (j+2:ℕ)) 0 ≤ 2*L := by
    have p := C.pos i
    apply (mul_le_of_le_one_left (le_max_right _ 0) (pow_le_one₀ hr.1 hr.2)).trans
    refine max_le (sub_le_self _ (by positivity) |>.trans ?_) (by positivity)
    rw [div_le_iff₀ p]
    nlinarith only [mul_le_mul_of_nonneg_left (C.lower i) h]
  have a : (⌊2*L⌋₊ : ℝ) ≤ 2*L := Nat.floor_le (by positivity)
  unfold tail
  calc
    _ ≤ L^2 / exp (L/2) * ∑ _i ∈ C.seen (L/2), (2*L) * (2*L) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      apply (Finset.sum_le_sum (s := Finset.range ⌊2*L⌋₊) (fun j _ => bound i j)).trans
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,density,count,show L / 2 / 2 = L / 4 by ring,
        show exp (L/2) = exp (L/4) * exp (L/4) by rw [← exp_add]; congr 1; ring,
        exp_neg]
      field_simp
      ring

theorem tail_zero {c : ℝ} (h : Tendsto C.density atTop (𝓝 c)) : Uniform C.tail 0 := by
  have big (n : ℝ) (p : 0 < n) : Tendsto (fun L : ℝ => L / n) atTop atTop := by
    simp only [div_eq_inv_mul]
    exact tendsto_id.const_mul_atTop (inv_pos.mpr p)
  have t : Tendsto (fun L : ℝ => 512 * C.density (L/2) * ((L/4)^3 * exp (-(L/4))))
      atTop (𝓝 0) := by
    have e := ((h.comp (big 2 (by norm_num))).const_mul 512).mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (big 4 (by norm_num)))
    rwa [mul_zero] at e
  intro ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ),t.eventually (gt_mem_nhds hε)] with L hL b
  intro r hr
  rw [sub_zero,abs_of_nonneg (C.tail_nonneg _ _ hr.1)]
  exact (C.tail_bound hL hr).trans b.le

end
assert_kernel_only tail_cutoff
assert_kernel_only tail_extend
assert_kernel_only tail_nonneg
assert_kernel_only tail_bound
assert_kernel_only tail_zero
end TetraStereo.Combinatorics.Universal.Erasure.Clocks
