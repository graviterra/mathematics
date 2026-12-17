import TetraStereo.Combinatorics.TernaryPrice

/-! # A conditional 116-vertex bound, with both population ranges explicit -/
namespace Zakharov.Lattice.Ternary
open Finset
open scoped Classical

variable {α β : Type} {F : Finset α} {J : Finset β} {n H : ℤ}
  {c t h g e : α → ℤ} {s d p r : β → ℤ}

/-- The finite families, their pointwise profiles and the global budgets.
F indexes carriers and J indexes colors outside their private colors. -/
structure Ledger (F : Finset α) (J : Finset β) (n H : ℤ)
    (c t h g e : α → ℤ) (s d p r : β → ℤ) : Prop where
  floor : 6 ≤ (F.card : ℤ)
  prices : ∀ a ∈ F, Price (c a) (t a) (h a) (g a) (e a)
  groups : ∀ i ∈ J, GroupCost (s i) (d i) (p i) (r i)
  colors : (J.card : ℤ) + ∑ a ∈ F, c a = 32
  vertices : ∑ i ∈ J, s i + ∑ a ∈ F, t a = n
  degrees : ∑ i ∈ J, d i + ∑ a ∈ F, t a ≤ 32*(F.card : ℤ)
  errors : ∑ i ∈ J, r i ≤ ∑ a ∈ F, e a
  pairs : ∑ i ∈ J, p i ≤ H + ∑ a ∈ F, h a
  few : (F.card : ℤ) ≤ 7 → 5*H + 44*(∑ a ∈ F, g a) ≤ 24*(275-2*n)
  many : 8 ≤ (F.card : ℤ) → 56*H + 495*(∑ a ∈ F, g a) ≤ 264*(275-2*n)

variable (L : Ledger F J n H c t h g e s d p r)
include L

theorem Ledger.small (m : (F.card : ℤ) ≤ 7) : n ≤ 116 := by
  have a := sum_le_sum (s:=F) (fun i hi => (L.prices i hi).small)
  have b := sum_le_sum (s:=J) (fun i hi => (L.groups i hi).small)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at a b
  have x := L.colors
  have y := L.vertices
  have z := L.degrees
  have u := L.errors
  have v := L.pairs
  have w := L.few m
  have cert : 108*n ≤ 11240 + 186*(F.card : ℤ) := by
    linarith only [a,b,x,y,z,u,v,w]
  omega

theorem Ledger.large (m : 8 ≤ (F.card : ℤ)) : n ≤ 116 := by
  have a := sum_le_sum (s:=F) (fun i hi => (L.prices i hi).large)
  have b := sum_le_sum (s:=J) (fun i hi => (L.groups i hi).large)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at a b
  have x := L.colors
  have y := L.vertices
  have v := L.pairs
  have w := L.many m
  omega

theorem Ledger.bound : n ≤ 116 := by
  by_cases m : (F.card : ℤ) ≤ 7
  · exact L.small m
  exact L.large (by omega)

assert_kernel_only Ledger.small
assert_kernel_only Ledger.large
assert_kernel_only Ledger.bound
#print axioms Zakharov.Lattice.Ternary.Ledger.bound
end Zakharov.Lattice.Ternary
