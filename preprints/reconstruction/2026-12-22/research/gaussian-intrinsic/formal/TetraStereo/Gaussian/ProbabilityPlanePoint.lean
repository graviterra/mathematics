import TetraStereo.Gaussian.ProbabilityMaskPortions

/-!
# Graviterra — coordinates on the triangle of two visible masses

The maximum metric is one half the sum metric on the total mass and
signed difference. Splitting the latter by sign preserves that sum.
-/

noncomputable section
namespace Graviterra.ProbabilityPlane
open Set

structure Point where
  a : ℝ
  b : ℝ
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  total_le : a+b ≤ 1

namespace Point
variable (x y : Point)

def total := x.a + x.b
def left := max (x.b-x.a) 0
def right := max (x.a-x.b) 0
def delta := max |x.a-y.a| |x.b-y.b|

theorem left_le : x.left ≤ x.total := by
  unfold left total
  exact max_le (by linarith only [x.a_nonneg]) (add_nonneg x.a_nonneg x.b_nonneg)

theorem right_le : x.right ≤ x.total := by
  unfold right total
  exact max_le (by linarith only [x.b_nonneg]) (add_nonneg x.a_nonneg x.b_nonneg)

theorem total_ok : x.total ∈ Icc (0:ℝ) 1 := ⟨add_nonneg x.a_nonneg x.b_nonneg,x.total_le⟩

theorem left_ok : x.left ∈ Icc (0:ℝ) 1 := ⟨le_max_right _ _,x.left_le.trans x.total_le⟩

theorem right_ok : x.right ∈ Icc (0:ℝ) 1 := ⟨le_max_right _ _,x.right_le.trans x.total_le⟩

theorem balance : x.right - x.left = x.a - x.b := by
  unfold left right
  rcases le_total x.a x.b with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    abel
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]

private theorem split_cost (s t : ℝ) :
    |max s 0 - max t 0| + |max (-t) 0 - max (-s) 0| = |s-t| := by
  have h (a b : ℝ) (e : b ≤ a) :
      |max a 0 - max b 0| + |max (-b) 0 - max (-a) 0| = |a-b| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max e (le_refl (0:ℝ)))),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max (neg_le_neg e) (le_refl (0:ℝ)))),
      abs_of_nonneg (sub_nonneg.mpr e)]
    have r (c : ℝ) : max c 0 - max (-c) 0 = c := by
      rcases le_total c 0 with f|f
      · rw [max_eq_right f,max_eq_left (neg_nonneg.mpr f),zero_sub,neg_neg]
      rw [max_eq_left f,max_eq_right (neg_nonpos.mpr f),sub_zero]
    linarith only [r a,r b]
  rcases le_total t s with e|e
  · exact h s t e
  rw [abs_sub_comm,abs_sub_comm (max (-t) _),abs_sub_comm s]
  exact h t s e

private theorem rotate (s t : ℝ) :
    |s+t|+|s-t| = 2*max |s| |t| := by
  have step (a b : ℝ) (e : |b| ≤ a) : |a+b| + |a-b| = 2*a := by
    rw [abs_of_nonneg (by linarith only [(abs_le.mp e).1] : 0 ≤ a+b),
      abs_of_nonneg (sub_nonneg.mpr (abs_le.mp e).2)]
    ring
  have same (a b : ℝ) (e : |b| ≤ |a|) : |a+b| + |a-b| = 2*|a| := by
    rcases le_total 0 a with f|f
    · rw [abs_of_nonneg f] at e ⊢
      exact step a b e
    rw [abs_of_nonpos f] at e ⊢
    have g := step (-a) (-b) (by rwa [abs_neg])
    rwa [← neg_add,show -a- -b = -(a-b) by abel,abs_neg,abs_neg] at g
  rcases le_total |s| |t| with e|e
  · rw [add_comm s t,abs_sub_comm,max_eq_right e,same t s e]
  rw [max_eq_left e,same s t e]

theorem cost :
    |x.left-y.left|/2 + |y.right-x.right|/2 + |y.total-x.total|/2 = x.delta y := by
  have h := split_cost (x.b-x.a) (y.b-y.a)
  rw [neg_sub,neg_sub] at h
  have g := rotate (x.a-y.a) (x.b-y.b)
  rw [show x.a-y.a+(x.b-y.b) = x.total-y.total by unfold total; ring,
    show x.a-y.a-(x.b-y.b) = -(x.b-x.a-(y.b-y.a)) by ring,abs_neg,
    abs_sub_comm x.total] at g
  unfold left right delta
  linarith only [h,g]

#print axioms balance
#print axioms left_le
#print axioms right_le
#print axioms cost

end Point
end Graviterra.ProbabilityPlane
end
