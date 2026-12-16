import TetraStereo.Combinatorics.LiftZRest

/-! An array of mass nineteen in the cube model is a single deletion
from the extremal vector. The middle labels are all occupied. -/
namespace Zakharov.Family.Cube19
open Ten Face ModelFilter

private theorem gap {a b c d e f g h i j k l m n : ℤ}
    (left : 3*(a+e+k+m)+(c+f+g+h+i+l) ≤ 24)
    (right : 3*(b+d+j+n)+(c+f+g+h+i+l) ≤ 24)
    (total : a+b+c+d+e+f+g+h+i+j+k+l+m+n=19)
    (p : 2*a+(a+e+k+m)+(c+f+g) ≤ 12)
    (q : 2*((b+d+j+n)-n)+(c+f+g) ≤ 12)
    (r : 2*((a+e+k+m)-a)+(h+i+l) ≤ 12)
    (s : 2*n+(b+d+j+n)+(h+i+l) ≤ 12) :
    11 ≤ c+f+g+h+i+l := by
  have tot : (a+e+k+m)+(b+d+j+n)+(c+f+g+h+i+l)=19 := by
    linear_combination total
  clear total
  generalize (a+e+k+m) = x at left p r tot
  generalize (b+d+j+n) = y at right q s tot
  have eq : c+f+g+h+i+l = (c+f+g)+(h+i+l) := by ring
  rw [eq] at left right tot ⊢
  generalize (c+f+g) = w at p q left right tot ⊢
  generalize (h+i+l) = z at r s left right tot ⊢
  omega

set_option maxHeartbeats 1500000 in
theorem force {a b c d e f g h i j k l m n : ℤ}
    (total : a+b+c+d+e+f+g+h+i+j+k+l+m+n=19)
    (hc : c ≤ 2) (hf : f ≤ 2) (hg : g ≤ 2) (hh : h ≤ 2) (hi : i ≤ 2) (hl : l ≤ 2)
    (u1 : a+c+e ≤ 4) (u2 : a+f+k ≤ 4) (u3 : a+g+m ≤ 4)
    (u4 : b+c+d ≤ 4) (u5 : b+f+j ≤ 4) (u6 : b+h+n ≤ 4)
    (u7 : d+g+j ≤ 4) (u8 : d+i+n ≤ 4) (u9 : e+h+k ≤ 4)
    (u10 : e+i+m ≤ 4) (u11 : j+l+n ≤ 4) (u12 : k+l+m ≤ 4) :
    a≤1 ∧ b≤1 ∧ c≤2 ∧ d≤1 ∧ e≤1 ∧ f≤2 ∧ g≤2 ∧ h≤2 ∧ i≤2 ∧
    j≤1 ∧ k≤1 ∧ l≤2 ∧ m≤1 ∧ n≤1 := by
  have left : 3*(a+e+k+m)+(c+f+g+h+i+l) ≤ 24 := by
    linear_combination u1+u2+u3+u9+u10+u12
  have right : 3*(b+d+j+n)+(c+f+g+h+i+l) ≤ 24 := by
    linear_combination u4+u5+u6+u7+u8+u11
  have big := gap left right total (by linear_combination u1+u2+u3)
    (by linear_combination u4+u5+u7) (by linear_combination u9+u10+u12)
    (by linear_combination u6+u8+u11)
  have size : 15 ≤ a+e+k+m+(c+f+g+h+i+l) ∧ 15 ≤ b+d+j+n+(c+f+g+h+i+l) := by
    clear * - left right total big
    omega
  refine ⟨?_,?_,hc,?_,?_,hf,hg,hh,hi,?_,?_,hl,?_,?_⟩
  · have u : 2*a ≤ 3 := by
      linear_combination u1+u2+u3+hh+hi+hl+size.1
    clear * - u
    omega
  · have u : 2*b ≤ 3 := by
      linear_combination u4+u5+u6+hg+hi+hl+size.2
    clear * - u
    omega
  · have u : 2*d ≤ 3 := by
      linear_combination u4+u7+u8+hf+hh+hl+size.2
    clear * - u
    omega
  · have u : 2*e ≤ 3 := by
      linear_combination u1+u9+u10+hf+hg+hl+size.1
    clear * - u
    omega
  · have u : 2*j ≤ 3 := by
      linear_combination u5+u7+u11+hc+hh+hi+size.2
    clear * - u
    omega
  · have u : 2*k ≤ 3 := by
      linear_combination u2+u9+u12+hc+hg+hi+size.1
    clear * - u
    omega
  · have u : 2*m ≤ 3 := by
      linear_combination u3+u10+u12+hc+hf+hh+size.1
    clear * - u
    omega
  · have u : 2*n ≤ 3 := by
      linear_combination u6+u8+u11+hc+hf+hg+size.2
    clear * - u
    omega

assert_kernel_only force
end Zakharov.Family.Cube19
