import TetraStereo.Combinatorics.UniversalRecoverBands
import TetraStereo.Combinatorics.UniversalRecoverFibers
import TetraStereo.Combinatorics.UniversalRecoverQuestion

/-! # Recover the pre-damage stabilizer using only anonymous counts after damage -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Function Defect

/-- Descending substitution, with a finite bound on depth. -/
def invert (n : ℕ) (b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, g => unfoldCounts b g / g -
      ∑ r ∈ (range (n+1)).filter (fun r => g ∣ r ∧ r ∣ n ∧ g < r), invert n b fuel r

theorem invert_exact (v : ZMod n → Bool) {fuel g : ℕ} (gn : g ∣ n) (depth : n-g < fuel) :
    invert n (traffic v) fuel g = band v g := by
  induction fuel generalizing g with
  | zero => omega
  | succ fuel ih =>
    have hp := Nat.pos_of_dvd_of_pos gn (NeZero.pos n)
    rw [invert,read_spread,spread_multiple v gn,Nat.mul_div_cancel_left _ hp,split_band v gn]
    have eq : (∑ r ∈ (range (n+1)).filter (fun r => g ∣ r ∧ r ∣ n ∧ g < r),
        invert n (traffic v) fuel r) =
        ∑ r ∈ (range (n+1)).filter (fun r => g ∣ r ∧ r ∣ n ∧ g < r), band v r := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨u,_,rn,lt⟩ := mem_filter.mp hr
      have b := mem_range.mp u
      exact ih rn (by omega)
    rw [eq,Nat.add_sub_cancel]

def oldReturn (n e : ℕ) (b : ℕ → ℕ) (g : ℕ) [NeZero n] : Bool :=
  decide (invert n b n g ≤ 2*e*(univ.filter (fun k : ZMod n => n.gcd k.val = g)).card)

theorem oldReturn_iff {p e g : ℕ} {E : Finset (ZMod n)} (hd : p ∣ n)
    (a : Periodic w (p : ZMod n)) (h : ∀ i, i ∉ E → w i = v i)
    (size : E.card ≤ e) (small : 2*e < n/p) (gn : g ∣ n) :
    oldReturn n e (traffic v) g = true ↔ Echo w g := by
  have hp := Nat.pos_of_dvd_of_pos gn (NeZero.pos n)
  rw [oldReturn,decide_eq_true_eq,invert_exact v gn (by have := NeZero.pos n; omega),
    band_test hd a h size small gn,echo_iff]

theorem all_shifts {p e : ℕ} {E : Finset (ZMod n)} (hd : p ∣ n)
    (a : Periodic w (p : ZMod n)) (h : ∀ i, i ∉ E → w i = v i)
    (size : E.card ≤ e) (small : 2*e < n/p) (k : ℕ) :
    oldReturn n e (traffic v) (n.gcd k) = true ↔ Echo w k := by
  rw [oldReturn_iff hd a h size small (Nat.gcd_dvd_left _ _),echo_iff,echo_iff]
  constructor
  · intro per
    obtain ⟨j,eq⟩ := Nat.gcd_dvd_right n k
    have r := per.nat_mul j
    rwa [show (k : ZMod n) = j*(↑(n.gcd k) : ZMod n) by rw [mul_comm,← Nat.cast_mul,← eq]]
  intro per
  exact common_period (by simp [Function.Periodic]) per

assert_kernel_only invert_exact
assert_kernel_only oldReturn_iff
assert_kernel_only all_shifts
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
