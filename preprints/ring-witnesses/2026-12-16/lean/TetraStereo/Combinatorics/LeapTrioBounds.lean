import TetraStereo.Combinatorics.LeapTrioBoundsCross

/-!
# Exceptional period-three cases on the seven-residue grid

A weight-one period-three source has ten up sites in each class.
At observed weights 41 and 43 there are at most zero and one added sites
respectively. The integer packing bound allows one class of size eleven.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
open Finset

variable {p j k W : ℕ} {x : ℕ → Bool} {w : ZMod 210 → Bool}

/-- Fill classes of capacity ten, optionally using an initial class of
capacity eleven when a single extra site is available. -/
def packed (m e : ℕ) :=
  let tens := fun a : ℕ => 100*(a/10) + (a%10)^2
  if e = 0 ∨ m < 11 then tens m else 121 + tens (m-11)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem pack_step :
    ∀ m ∈ List.range 44, ∀ e ∈ List.range 2, ∀ c ∈ List.range 12, ∀ z ∈ List.range 2,
      z+e ≤ 1 → c ≤ 10+z → c^2 + packed m e ≤ packed (c+m) (z+e) := by
  decide +kernel

theorem packing (c z : Fin j → ℕ) (s : Finset (Fin j)) (cap : ∀ i, c i ≤ 10+z i)
    (small : ∑ i ∈ s, c i ≤ 43) (one : ∑ i ∈ s, z i ≤ 1) :
    (∑ i ∈ s, c i ^ 2) ≤ packed (∑ i ∈ s, c i) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [sum_insert fresh] at small one
    rw [sum_insert fresh,sum_insert fresh,sum_insert fresh]
    have h := ih (by omega) (by omega)
    have b := cap i
    exact (Nat.add_le_add_left h (c i ^ 2)).trans
      (pack_step _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega))
        _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) one b)

theorem cap41 (src : PrimeWord 210 3 x) (loss : Close x w 29)
    (wt : weight 3 x = 1) (size : upCount w = 41) : ∀ i, counts w 7 i ≤ 10 := by
  obtain ⟨z,h,c⟩ := error_budget (j := 7) src loss wt size (by decide) (by decide) (by decide)
  change (∑ i, z i) ≤ 0 at h
  intro i
  have t : z i ≤ ∑ a, z a := single_le_sum (fun a _ => Nat.zero_le (z a)) (mem_univ i)
  have b : counts w 7 i ≤ 10+z i := c i
  omega

theorem sharp41 (src : PrimeWord 210 3 x) (loss : Close x w 29)
    (wt : weight 3 x = 1) (size : upCount w = 41) : mom w 7 ≤ 401 := by
  have a := cap41 src loss wt size
  have sz := (sum_counts w (by decide : 7 ∣ 210)).trans size
  have h := packing (counts w 7) (fun _ => 0) univ a (by omega) (by simp)
  rw [sz,sum_const_zero] at h
  exact h

theorem sharp43 (src : PrimeWord 210 3 x) (loss : Close x w 29)
    (wt : weight 3 x = 1) (size : upCount w = 43) : mom w 7 ≤ 425 := by
  obtain ⟨z,h,c⟩ := error_budget (j := 7) src loss wt size (by decide) (by decide) (by decide)
  change (∑ i, z i) ≤ 1 at h
  have sz := (sum_counts w (by decide : 7 ∣ 210)).trans size
  have b := packing (counts w 7) z univ c sz.le h
  rw [sz] at b
  rcases (show (∑ i, z i) = 0 ∨ (∑ i, z i) = 1 by omega) with zero|one
  · rw [zero] at b
    exact b.trans (by decide)
  rw [one] at b
  exact b

theorem bound43 (src : PrimeWord 210 3 x) (loss : Close x w 29)
    (wt : weight 3 x = 1) (size : upCount w = 43) : mom w 7 ≤ 437 :=
  (sharp43 src loss wt size).trans (by decide)

assert_kernel_only own_bound
assert_kernel_only cross_bound
assert_kernel_only pack_step
assert_kernel_only packing
assert_kernel_only cap41
assert_kernel_only sharp41
assert_kernel_only sharp43
assert_kernel_only bound43

end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
