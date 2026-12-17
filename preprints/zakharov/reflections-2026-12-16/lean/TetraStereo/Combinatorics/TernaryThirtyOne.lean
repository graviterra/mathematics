import TetraStereo.Combinatorics.TernaryPadded

/-! # Excluding the two numerical profiles for 32 old labels in rank four

Geometric inputs, including the existence of these profiles, are separate.
The proof uses integer tangents and an incidence inequality.
-/
namespace Zakharov.Lattice.Ternary.RankFour
open Finset

def Degrees (s d : ℤ) : Prop :=
  0 ≤ s ∧ 0 ≤ d ∧ 2*s-2 ≤ d ∧ (s = 3 → 5 ≤ d) ∧ (4 ≤ s → 2*s ≤ d)

def Tight (s d : ℤ) : Prop :=
  (s = 3 → 6 ≤ d) ∧ (s = 4 → 9 ≤ d) ∧ (5 ≤ s → 3*s ≤ d)

theorem pair_tangent {p s : ℤ} (hp : 2*p = s*(s-1)) : 3*s-6 ≤ p := by
  rcases le_or_gt s 3 with h|h
  · nlinarith [mul_nonneg (show 0 ≤ 3-s by omega) (show 0 ≤ 4-s by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ s-3 by omega) (show 0 ≤ s-4 by omega)]

theorem ordinary_tangent {p s d : ℤ} (hp : 2*p = s*(s-1))
    (hd : Degrees s d) : 11*s-15 ≤ p+3*d := by
  obtain ⟨a,b,c,e,f⟩ := hd
  by_cases h : 4 ≤ s
  · have hh := f h
    rcases le_or_gt s 5 with h'|h'
    · nlinarith [mul_nonneg (show 0 ≤ 5-s by omega) (show 0 ≤ 6-s by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ s-5 by omega) (show 0 ≤ s-6 by omega)]
  have hs : s ≤ 3 := by omega
  interval_cases s <;> norm_num at * <;> omega

theorem tight_tangent {p s d : ℤ} (hp : 2*p = s*(s-1))
    (hd : Degrees s d) (ht : Tight s d) : 6*s-9 ≤ p+d := by
  obtain ⟨a,b,c,_,_⟩ := hd
  obtain ⟨e,f,g⟩ := ht
  have hp' := pair_tangent hp
  by_cases hs : s ≤ 2
  · interval_cases s <;> norm_num at * <;> omega
  omega

variable {ι : Type} {J : Finset ι} {s p d : ι → ℤ} {m x y z : ℤ}

theorem ordinary_impossible
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (col : (J.card : ℤ) + m+x+y+z = 16)
    (pop : (∑ i ∈ J, s i) = 32-y-2*z)
    (deg : ∑ i ∈ J, d i ≤ 9*m-y-2*z)
    (hp : ∀ i ∈ J, 2*p i = s i*(s i-1))
    (hd : ∀ i ∈ J, Degrees (s i) (d i))
    (ht : x+y = 0 → ∀ i ∈ J, Tight (s i) (d i))
    (cost : (m-1)*((∑ i ∈ J, p i)-(4*m+2*x+y-z)) ≤ m*(27-2*m)) :
    False := by
  let H := (∑ i ∈ J, p i)-(4*m+2*x+y-z)
  have a := sum_le_sum (s:=J) (fun i hi => (hd i hi).2.2.1)
  have b := sum_le_sum (s:=J) (fun i hi => pair_tangent (hp i hi))
  have c := sum_le_sum (s:=J) (fun i hi => ordinary_tangent (hp i hi) (hd i hi))
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at a b c
  have low : 5 ≤ m := by omega
  have big : m ≤ 7 := by
    by_contra! h
    have large : 16 ≤ H := by unfold H; omega
    change (m-1)*H ≤ m*(27-2*m) at cost
    nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ H-16 by omega),
      mul_nonneg (show 0 ≤ m-8 by omega) (show 0 ≤ m-8 by omega)]
  have budget : H ≤ 36-3*m := by
    change (m-1)*H ≤ m*(27-2*m) at cost
    interval_cases m <;> omega
  unfold H at budget
  by_cases e : x+y = 0
  · have r := sum_le_sum (s:=J) (fun i hi => tight_tangent (hp i hi) (hd i hi) (ht e i hi))
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at r
    omega
  omega

def Special (c t h g e : ℤ) : Prop :=
  0 ≤ t ∧
    ((c = 2 ∧ t ≤ 2 ∧ 2*h ≤ 9-t ∧ g = 0 ∧ e = 0) ∨
     (3 ≤ c ∧ t ≤ 1 ∧ 2*h ≤ 12-t ∧ g = -1 ∧ e = 1) ∨
     (3 ≤ c ∧ 2 ≤ t ∧ t ≤ 4 ∧ 2*h ≤ 9-t ∧ g = -1 ∧ e = 0) ∨
     (4 ≤ c ∧ t < c ∧ 2*h ≤ 9-t ∧ g = -5 ∧ e = 0))

theorem saturated_impossible {c t h g e : ℤ} (hs : Special c t h g e)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (col : (J.card : ℤ) + m+x+y+z+c = 16)
    (pop : (∑ i ∈ J, s i) = 32-t-y-2*z)
    (inc : 2*(32-t-y-2*z)-2*J.card+t+y+2*z-e ≤ 8*m+9)
    (hp : ∀ i ∈ J, 2*p i = s i*(s i-1))
    (cost : (∑ i ∈ J, p i) ≤ h+3*m+3*x+2*y+26-g-2*m) :
    False := by
  have b := sum_le_sum (s:=J) (fun i hi => pair_tangent (hp i hi))
  simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at b
  unfold Special at hs
  have low : 5 ≤ m := by omega
  omega

assert_kernel_only pair_tangent
assert_kernel_only ordinary_tangent
assert_kernel_only tight_tangent
assert_kernel_only ordinary_impossible
assert_kernel_only saturated_impossible
#print axioms ordinary_impossible
#print axioms saturated_impossible
end Zakharov.Lattice.Ternary.RankFour
