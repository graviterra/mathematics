import TetraStereo.Combinatorics.UniversalRecoverPooled

/-!
# Integral lower bound at the true period

Round the guaranteed mass of retained sites upwards before applying
the two-part Cauchy bound. Normalization puts the retained mass on
the increasing side of the quadratic in both residue grids.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
open Finset

variable {p j k W : ℕ} {x : ℕ → Bool} {w : ZMod 210 → Bool}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem rounded_side (hp : p = 5 ∨ p = 7) (pos : 0 < k) (lt : k < p)
    (f : feasible p k W) (norm : W ≤ 105) :
    2*k*W ≤ p*(2*((W+k*(210/p)+1-29)/2)) := by
  have check : ∀ p ∈ ([5,7] : List ℕ), ∀ k ∈ List.range p, 0 < k →
      ∀ W ∈ List.range 106, feasible p k W →
        2*k*W ≤ p*(2*((W+k*(210/p)+1-29)/2)) := by decide +kernel
  exact check p (by simp; exact hp) k (List.mem_range.mpr lt) pos W
    (List.mem_range.mpr (by omega)) f

theorem own_bound (src : PrimeWord 210 p x) (loss : Close x w 29)
    (wt : weight p x = k) (size : upCount w = W) (norm : W ≤ 105) (hp : p = 5 ∨ p = 7) :
    let a := (W+k*(210/p)+1-29)/2
    (p-k)*a^2 + k*(W-a)^2 ≤ k*(p-k)*mom w p := by
  obtain ⟨_,pn,hx⟩ := src
  obtain ⟨f,h,_⟩ := constraints pn hx loss
  rw [wt,size] at f h
  let a := (W+k*(210/p)+1-29)/2
  have low : 2*a ≤ 2*(∑ i ∈ ups p x, counts w p i) := by unfold a; omega
  have side : 2*k*W ≤ p*(2*a) :=
    rounded_side hp (by rw [← wt]; exact hx.2.1) (by rw [← wt]; exact hx.2.2) f norm
  have z := moment_lower_mono (counts w p) (ups p x) low
  rw [ups_card,wt,sum_counts w pn,size] at z
  have b := z side
  rw [show 2*W - 2*a = 2*(W-a) by omega] at b
  change (p-k)*a^2 + k*(W-a)^2 ≤ k*(p-k)*mom w p
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  unfold mom
  calc
    _ = (p-k)*(2*a)^2 + k*(2*(W-a))^2 := by ring
    _ ≤ 4*k*(p-k)*(∑ i, counts w p i ^ 2) := b
    _ = _ := by ring

assert_kernel_only rounded_side
assert_kernel_only own_bound

end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
