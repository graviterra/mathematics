import TetraStereo.KernelOnly
import Mathlib.Data.Nat.Prime.Basic

/-! # Seven mixed readings

The bits are computed by square tests modulo 3, 5 and 7. The finite
calculation uses the kernel's natural number operations throughout.
-/

namespace ArithmeticReconstruction.Seven

def primes : List ℕ := [11, 13, 17, 19, 23, 37, 41]

def nonsquare (p m : ℕ) : Bool := !((List.range m).any fun x => x*x % m == p % m)

def label (p : ℕ) : ℕ :=
  4 * (nonsquare p 3).toNat + 2 * (nonsquare p 5).toNat + (nonsquare p 7).toNat

def keep (x z : ℕ) : Bool :=
  (x / 4 % 2 * (z / 4 % 2) + x / 2 % 2 * (z / 2 % 2) + x % 2 * (z % 2)) % 2 == 0

def reading (z : ℕ) := ((primes.filter fun p => keep (label p) z)).prod

def numerator (x : ℕ) := (((List.range 8).filter (keep x)).map reading).prod

def denominator (x : ℕ) := (((List.range 8).filter fun z => !(keep x z)).map reading).prod

theorem input : primes.prod = 1611580399 ∧
    primes.Nodup ∧ ∀ p ∈ primes, Nat.Prime p := by decide +kernel

theorem labels : primes.map label = [4, 3, 7, 1, 6, 2, 5] := by decide +kernel

theorem readings : (List.range 8).map reading =
    [1611580399, 9361, 8569, 2431, 9139, 25789, 7429, 12259] := by decide +kernel

theorem all_targets : ∀ p ∈ primes,
    0 < denominator (label p) ∧ numerator (label p) = denominator (label p) * p^4 := by
  decide +kernel

theorem recover_seventeen (n : ℕ) :
    numerator 7 = denominator 7 * n^4 ↔ n = 17 := by
  have hp : 0 < denominator 7 ∧ numerator 7 = denominator 7 * 17^4 := by
    decide +kernel
  rw [hp.2]
  exact ⟨fun e => (Nat.pow_left_injective (by decide : 4 ≠ 0)
    (Nat.eq_of_mul_eq_mul_left hp.1 e)).symm, fun e => by rw [e]⟩

assert_kernel_only input
assert_kernel_only labels
assert_kernel_only readings
assert_kernel_only all_targets
assert_kernel_only recover_seventeen

end ArithmeticReconstruction.Seven
