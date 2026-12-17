import TetraStereo.Combinatorics.TernaryRange

/-! # A sharper numerical test using the projection of parallel chords

Here e is twice the allowance for the excess over three degree-two
vertices. The geometric bounds on parallel chords remain written inputs.
-/
namespace Zakharov.Lattice.Ternary
open Finset
open scoped Classical


def Price2 (c t h g e : ℤ) : Prop :=
  (c = 1 ∧ t = 0 ∧ h ≤ 11 ∧ g = 1 ∧ e = 0) ∨
  (c = 2 ∧ g = 1 ∧ ((t = 0 ∧ h ≤ 24 ∧ e = 9) ∨
    (t = 1 ∧ h ≤ 20 ∧ e = 9) ∨ (t = 2 ∧ h ≤ 16 ∧ e = 0))) ∨
  (c = 3 ∧ g = 0 ∧ ((t = 0 ∧ h ≤ 33 ∧ e = 16) ∨
    (t = 1 ∧ h ≤ 26 ∧ e = 16) ∨ (t = 2 ∧ h ≤ 23 ∧ e = 13) ∨
    (t = 3 ∧ h ≤ 17 ∧ e = 6) ∨ (t = 4 ∧ h ≤ 11 ∧ e = 0)))

theorem Price2.small {c t h g e} (p : Price2 c t h g e) :
    348 ≤ 370*c - 130*t - 10*h + 88*g - 15*e := by
  unfold Price2 at p
  omega

theorem Price2.eight {c t h g e} (p : Price2 c t h g e) :
    1036 ≤ 1176*c - 420*t - 56*h + 495*g - 28*e := by
  unfold Price2 at p
  omega

theorem Price2.large {c t h g e} (p : Price2 c t h g e) :
    803 ≤ 924*c - 294*t - 56*h + 495*g := by
  unfold Price2 at p
  omega

def GroupCost2 (s d p r : ℤ) : Prop :=
  GroupCost s d p r ∧ (5 ≤ s → 3*s-3 ≤ d+r)

theorem GroupCost2.small {s d p r} (b : GroupCost2 s d p r) :
    16*s - 37 ≤ p + 3*d + 3*r := by
  obtain ⟨⟨n,m,k,l,a,u,_⟩,v⟩ := b
  have tg : 7*s - 28 ≤ p := by
    rcases show s ≤ 7 ∨ 8 ≤ s by omega with h | h
    · nlinarith [mul_nonneg (show 0 ≤ 7-s by omega) (show 0 ≤ 8-s by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ s-7 by omega) (show 0 ≤ s-8 by omega)]
  by_cases big : 5 ≤ s
  · omega
  interval_cases s <;> norm_num at k <;> omega

theorem GroupCost2.eight {s d p r} (b : GroupCost2 s d p r) :
    17*s - 42 ≤ 2*p + 2*d + 2*r := by
  have t := b.1.large
  obtain ⟨⟨n,m,k,l,a,u,_⟩,v⟩ := b
  by_cases big : 5 ≤ s
  · omega
  interval_cases s <;> norm_num at k <;> omega

theorem GroupCost2.large {s d p r} (b : GroupCost2 s d p r) :
    21*s - 66 ≤ 4*p := by
  have t := b.1.large
  have k := b.1.2.2.1
  have tg : 5*s - 15 ≤ p := by
    rcases show s ≤ 5 ∨ 6 ≤ s by omega with h | h
    · nlinarith [mul_nonneg (show 0 ≤ 5-s by omega) (show 0 ≤ 6-s by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ s-5 by omega) (show 0 ≤ s-6 by omega)]
  omega

assert_kernel_only Price2.small
assert_kernel_only Price2.eight
assert_kernel_only Price2.large
assert_kernel_only GroupCost2.small
assert_kernel_only GroupCost2.eight
assert_kernel_only GroupCost2.large
end Zakharov.Lattice.Ternary
