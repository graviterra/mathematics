import TetraStereo.Combinatorics.TernaryThirtyOne

/-! # Rank five under the size-or-chord budgets with a four-flat cap of 31 -/
namespace Zakharov.Lattice.Ternary
open Finset
open scoped Classical

theorem Price2.frontEight {c t h g e} (pr : Price2 c t h g e) :
    1091 ≤ 1212*c - 432*t - 56*h + 495*g - 30*e := by
  unfold Price2 at pr
  omega

theorem Price2.frontMany {c t h g e} (pr : Price2 c t h g e) :
    749 ≤ 870*c - 285*t - 56*h + 495*g := by
  unfold Price2 at pr
  omega

theorem GroupCost2.frontBounds {s d p r} (b : GroupCost2 s d p r) :
    492*s-1212 ≤ 56*p+60*d+60*r ∧ 285*s-870 ≤ 56*p := by
  obtain ⟨⟨n,m,k,l,a,u,_⟩,v⟩ := b
  have tg : 6*s-21 ≤ p := by
    rcases show s ≤ 6 ∨ 7 ≤ s by omega with h|h
    · nlinarith [mul_nonneg (show 0 ≤ 6-s by omega) (show 0 ≤ 7-s by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ s-6 by omega) (show 0 ≤ s-7 by omega)]
  have tf : 5*s-15 ≤ p := by
    rcases show s ≤ 5 ∨ 6 ≤ s by omega with h|h
    · nlinarith [mul_nonneg (show 0 ≤ 5-s by omega) (show 0 ≤ 6-s by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ s-5 by omega) (show 0 ≤ s-6 by omega)]
  by_cases big : 5 ≤ s
  · omega
  interval_cases s <;> norm_num at k <;> omega

variable {α β : Type} {F : Finset α} {J : Finset β} {n H : ℤ}
  {c t h g e : α → ℤ} {s d p r : β → ℤ}

theorem Tight.frontier (L : Tight F J n H c t h g e s d p r)
    (deg : (∑ i ∈ J, d i) ≤ 31*(F.card : ℤ) - ∑ a ∈ F, t a)
    (pay : 8 ≤ (F.card : ℤ) → 56*H + 495*(∑ a ∈ F, g a) ≤ 264*(274-2*n)) :
    n ≤ 114 := by
  have x := L.colors
  have y := L.vertices
  have u := L.errors
  have v := L.pairs
  by_cases m : (F.card : ℤ) ≤ 7
  · have a := sum_le_sum (s:=F) (fun i hi => (L.prices i hi).small)
    have b := sum_le_sum (s:=J) (fun i hi => (L.groups i hi).small)
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at a b
    have cert : 256*n ≤ 25040 + 612*(F.card : ℤ) := by
      linarith only [a,b,x,y,L.degrees,u,v,L.few m]
    omega
  have w := pay (by omega)
  by_cases k : (F.card : ℤ) = 8
  · have a := sum_le_sum (s:=F) (fun i hi => (L.prices i hi).frontEight)
    have b := sum_le_sum (s:=J) (fun i hi => (L.groups i hi).frontBounds.1)
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at a b
    omega
  have a := sum_le_sum (s:=F) (fun i hi => (L.prices i hi).frontMany)
  have b := sum_le_sum (s:=J) (fun i hi => (L.groups i hi).frontBounds.2)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at a b
  omega

assert_kernel_only Price2.frontEight
assert_kernel_only Price2.frontMany
assert_kernel_only GroupCost2.frontBounds
assert_kernel_only Tight.frontier
#print axioms Tight.frontier
end Zakharov.Lattice.Ternary
