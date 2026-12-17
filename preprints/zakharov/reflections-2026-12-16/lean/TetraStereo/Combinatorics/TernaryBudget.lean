import TetraStereo.Combinatorics.TernaryCycles

/-! # Payment at 122 with a single exceptional private family

Amounts use five times the units in the written proof. Geometric profiles,
the initial pair budget and the incidence estimate are hypotheses.
-/
namespace Zakharov.At122
open Finset

def base (c t b h : ℤ) : ℤ := 105*c - 30*t + 5*b - 5*h

/-- c counts private colors, t their old vertices, b their old pairs,
h old pairs centered at private sites, P is 15w+9v. -/
def Ordinary (c t b h P : ℤ) : Prop := 0 ≤ b ∧
    ((c = 1 ∧ t = 0 ∧ h ≤ 11 ∧ 24 ≤ P) ∨
     (c = 2 ∧ 24 ≤ P ∧
         ((t = 0 ∧ h ≤ 24) ∨ (t = 1 ∧ h ≤ 20) ∨ (t = 2 ∧ h ≤ 16))) ∨
     (c = 3 ∧ 0 ≤ P ∧
         ((t = 0 ∧ h ≤ 33) ∨ (1 ≤ t ∧ t ≤ 2 ∧ h ≤ 26) ∨
          (t = 3 ∧ h ≤ 19) ∨ (t = 4 ∧ h ≤ 11))))

def Special (c t b h P : ℤ) : Prop := 0 ≤ b ∧ t-c ≤ b ∧ 2*t-3*c ≤ b ∧
    ((c = 3 ∧ t ≤ 4 ∧ h ≤ 35 ∧ 24 ≤ P) ∨
     (c = 4 ∧ -48 ≤ P ∧
         ((t ≤ 8 ∧ h ≤ 11) ∨ (t ≤ 7 ∧ h ≤ 22) ∨
          (t ≤ 6 ∧ h ≤ 37) ∨ (t = 0 ∧ h ≤ 44))) ∨
     (c = 5 ∧
         ((t ≤ 12 ∧ h ≤ 0 ∧ -120 ≤ P) ∨
          (t ≤ 12 ∧ h ≤ 11 ∧ -84 ≤ P) ∨
          (t ≤ 12 ∧ h ≤ 22 ∧ -57 ≤ P) ∨
          (t ≤ 11 ∧ h ≤ 33 ∧ -39 ≤ P) ∨
          (t ≤ 10 ∧ h ≤ 44 ∧ -30 ≤ P) ∨
          (t ≤ 9 ∧ h ≤ 48 ∧ -30 ≤ P) ∨
          (t = 0 ∧ h ≤ 55 ∧ -30 ≤ P))))

variable {c t b h P M : ℤ}

theorem ordinary_cost (m : 6 ≤ M) (ok : Ordinary c t b h P) :
    94*M ≤ M*base c t b h + (2*M-1)*P := by
  have lo : 564 ≤ 6*base c t b h + 11*P := by unfold Ordinary at ok; unfold base; omega
  have slope : 94 ≤ base c t b h + 2*P := by unfold Ordinary at ok; unfold base; omega
  have hm := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr slope)
  linarith only [hm,lo]

theorem exceptional_cost (m : 6 ≤ M) (ok : Special c t b h P) :
    36-31*M ≤ M*base c t b h + (2*M-1)*P := by
  have lo : -150 ≤ 6*base c t b h + 11*P := by unfold Special at ok; unfold base; omega
  have slope : -31 ≤ base c t b h + 2*P := by unfold Special at ok; unfold base; omega
  have hm := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr slope)
  linarith only [hm,lo]

theorem share {k s r a : ℤ} (count : 1 ≤ k ∧ k ≤ 3)
    (old : 0 ≤ a ∧ a ≤ 3) (cap : 0 ≤ s ∧ s ≤ a + 3 - k)
    (cost : 2*r = (s-6)*(s-7)) : k*(7-2*a) ≤ r := by
  obtain ⟨klo,khi⟩ := count
  obtain ⟨alo,ahi⟩ := old
  obtain ⟨slo,shi⟩ := cap
  have top : s ≤ 5 := by omega
  interval_cases k <;> interval_cases s <;> norm_num at * <;> omega

/-- Include ordinary carriers in F, treating one selected carrier separately.
If all are ordinary, any one can be selected. The necessary budget already
allows for the pair-family payments and binary surplus. -/
theorem impossible {α : Type} {F : Finset α} {c t b h P : α → ℤ}
    {c₀ t₀ b₀ h₀ P₀ : ℤ} (size : M = (F.card : ℤ)+1)
    (incidence : 180+M-24 ≤ 32*M)
    (usual : ∀ i ∈ F, Ordinary (c i) (t i) (b i) (h i) (P i))
    (picked : Ordinary c₀ t₀ b₀ h₀ P₀ ∨ Special c₀ t₀ b₀ h₀ P₀)
    (budget : (∑ i ∈ F, (M*base (c i) (t i) (b i) (h i) + (2*M-1)*P i)) +
      (M*base c₀ t₀ b₀ h₀ + (2*M-1)*P₀) ≤ 444*M) : False := by
  have m : 6 ≤ M := by omega
  have regular := sum_le_sum (s:=F) (fun i hi => ordinary_cost m (usual i hi))
  simp only [sum_const, nsmul_eq_mul] at regular
  have special : 36-31*M ≤ M*base c₀ t₀ b₀ h₀ + (2*M-1)*P₀ := by
    rcases picked with h|h
    · exact le_trans (by omega) (ordinary_cost m h)
    · exact exceptional_cost m h
  have count : 5 ≤ (F.card : ℤ) := by omega
  have total := mul_nonneg (sub_nonneg.mpr count) (sub_nonneg.mpr m)
  linarith only [total,regular,special,budget,m,size]

assert_kernel_only ordinary_cost
assert_kernel_only exceptional_cost
assert_kernel_only share
assert_kernel_only impossible
#print axioms Zakharov.At122.impossible
end Zakharov.At122
