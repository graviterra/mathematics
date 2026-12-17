import TetraStereo.Combinatorics.TernaryLimit

/-! # Integer certificates for two weighted counts

The inputs are numerical inequalities. Deriving the incidence and
midpoint hypotheses from the geometry is separate written work.
-/
namespace Zakharov.Lattice.Ternary
open Finset
open scoped Classical

/-- Columns are reserved colors, vertices in them, private pairs,
net reserved residue count and the incidence correction allowance. -/
def Price (c t h g e : ℤ) : Prop :=
  (c = 1 ∧ t = 0 ∧ h ≤ 11 ∧ g = 1 ∧ e = 0) ∨
  (c = 2 ∧ g = 1 ∧ ((t = 0 ∧ h ≤ 29 ∧ e = 5) ∨
    (t = 1 ∧ h ≤ 22 ∧ e = 0) ∨ (t = 2 ∧ h ≤ 16 ∧ e = 0))) ∨
  (c = 3 ∧ g = 0 ∧ e = 4 ∧ ((t = 0 ∧ h ≤ 33) ∨
    (t = 1 ∧ h ≤ 26) ∨ (t = 2 ∧ h ≤ 26) ∨ (t = 3 ∧ h ≤ 19) ∨ (t = 4 ∧ h ≤ 11)))

theorem Price.small {c t h g e} (p : Price c t h g e) :
    134 ≤ 145*c - 50*t - 5*h + 44*g - 10*e := by
  unfold Price at p
  omega

theorem Price.large {c t h g e} (p : Price c t h g e) :
    887 ≤ 1008*c - 308*t - 56*h + 495*g := by
  unfold Price at p
  omega

/-- A remaining binary class of size s, with d incidences, p pairs
and r exceptions to the limit of four degree-two vertices. -/
def GroupCost (s d p r : ℤ) : Prop :=
  0 ≤ s ∧ 0 ≤ d ∧ s*(s-1) ≤ 2*p ∧ 0 ≤ r ∧
    (s = 3 → 3 ≤ d) ∧ (s = 4 → 7 ≤ d) ∧ (5 ≤ s → 3*s-4 ≤ d+r)

theorem GroupCost.small {s d p r} (b : GroupCost s d p r) :
    12*s - 29 ≤ p + 2*d + 2*r := by
  obtain ⟨n,m,k,l,a,u,v⟩ := b
  have low : 0 ≤ p := by
    rcases show s = 0 ∨ 1 ≤ s by omega with h | h <;> nlinarith
  have tg : 6*s - 21 ≤ p := by
    rcases show s ≤ 6 ∨ 7 ≤ s by omega with h | h
    · nlinarith [mul_nonneg (show 0 ≤ 6-s by omega) (show 0 ≤ 7-s by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ s-6 by omega) (show 0 ≤ s-7 by omega)]
  by_cases big : 5 ≤ s
  · omega
  interval_cases s <;> norm_num at k <;> omega

theorem GroupCost.large {s d p r} (b : GroupCost s d p r) :
    11*s - 36 ≤ 2*p := by
  nlinarith [b.2.2.1,sq_nonneg (s-6)]

theorem pair_price {h w v : ℤ} (p :
    (h ≤ 8 ∧ 1 ≤ w ∧ 1 ≤ v) ∨
    (h ≤ 4 ∧ 0 ≤ w ∧ 2 ≤ v) ∨ (h ≤ 9 ∧ 0 ≤ w ∧ 3 ≤ v) ∨
    (h = 0 ∧ 0 ≤ w ∧ 0 ≤ v)) :
    h ≤ 5*w+3*v ∧ 4*h ≤ 21*w+12*v := by
  omega

assert_kernel_only Price.small
assert_kernel_only Price.large
assert_kernel_only GroupCost.small
assert_kernel_only GroupCost.large
assert_kernel_only pair_price
end Zakharov.Lattice.Ternary
