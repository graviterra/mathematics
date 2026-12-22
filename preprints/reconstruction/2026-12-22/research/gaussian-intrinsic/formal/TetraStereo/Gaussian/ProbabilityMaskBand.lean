import TetraStereo.Gaussian.ScalarRealBracket

/-!
# Graviterra — a single family fills the entire sharp observation band

The parameter is the larger visible share. Increasing it moves the first
degree to the left. Every integer sample stays fixed, while at every
real length all values between the pointwise extremes occur.
-/

noncomputable section
namespace Graviterra.RealDegree.Bracket
open Set
variable {a q y : ℝ}

def rangeA := Icc (5/12:ℝ) (1/2)

def family (a q : ℝ) := max (q*a-1) 0 + max (q*(5/6-a)-1) 0

theorem left : family (5/12) = low := by
  funext q
  rw [family,show (5:ℝ)/6-5/12=5/12 by norm_num,low]
  rcases le_total (q*(5/12)-1) 0 with h|h
  · rw [max_eq_right h,max_eq_right (by linarith only [h] : q*(5/6)-2 ≤ 0),add_zero]
  rw [max_eq_left h,max_eq_left (by linarith only [h] : 0 ≤ q*(5/6)-2)]
  ring

theorem right : family (1/2) = high := by
  funext q
  rw [family,show (5:ℝ)/6-1/2 = 1/3 by norm_num,high]

theorem early (h : a ∈ rangeA) (le : q ≤ 2) : family a q = 0 := by
  have x := mul_le_mul_of_nonneg_right le (show 0 ≤ a by linarith only [h.1])
  have y' := mul_le_mul_of_nonneg_right le (show 0 ≤ 5/6-a by linarith only [h.2])
  rw [family,max_eq_right (by linarith only [h.2,x] : q*a-1 ≤ 0),
    max_eq_right (by linarith only [h.1,y'] : q*(5/6-a)-1 ≤ 0),add_zero]

theorem late (h : a ∈ rangeA) (le : 3 ≤ q) : family a q = low q := by
  have x := mul_le_mul_of_nonneg_right le (show 0 ≤ a by linarith only [h.1])
  have y' := mul_le_mul_of_nonneg_right le (show 0 ≤ 5/6-a by linarith only [h.2])
  rw [family,max_eq_left (by linarith only [h.1,x] : 0 ≤ q*a-1),
    max_eq_left (by linarith only [h.2,y'] : 0 ≤ q*(5/6-a)-1),low_eq le]
  ring

theorem integer (h : a ∈ rangeA) (n : ℕ) : family a ((n:ℝ)+1) = grid n := by
  rcases le_or_gt n 1 with b|b
  · have e : (n:ℝ) ≤ 1 := by exact_mod_cast b
    have t : (n:ℝ)+1 ≤ 2 := by linarith only [e]
    rw [early h t,grid,← left,early (by norm_num [rangeA]) t]
  have e : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n from b)
  exact late h (by linarith only [e])

theorem through (lo : low q ≤ y) (hi : y ≤ high q) :
    ∃ a ∈ rangeA, family a q = y := by
  rcases le_or_gt q 2 with b|b
  · have l : low q = 0 := by rw [← left,early (by norm_num [rangeA]) b]
    have h : high q = 0 := by rw [← right,early (by norm_num [rangeA]) b]
    exact ⟨5/12,by norm_num [rangeA],by rw [left]; linarith only [l,h,lo,hi]⟩
  rcases le_or_gt 3 q with c|c
  · exact ⟨5/12,by norm_num [rangeA],by rw [left]; linarith only [low_eq c,high_eq c,lo,hi]⟩
  rw [high,max_eq_right (by linarith only [c] : q*(1/3)-1 ≤ 0),add_zero,
    max_eq_left (by linarith only [b] : 0 ≤ q*(1/2)-1)] at hi
  have p : 0 < q := by linarith only [b]
  have l := (le_max_left _ _).trans lo
  have z := (le_max_right _ _).trans lo
  refine ⟨(y+1)/q,⟨(le_div_iff₀ p).mpr (by linarith only [l,z]),
    (div_le_iff₀ p).mpr (by linarith only [hi])⟩,?_⟩
  rw [family,mul_sub,mul_div_cancel₀ _ p.ne',add_sub_cancel_right,max_eq_left z,
    max_eq_right (by linarith only [l] : q*(5/6)-(y+1)-1 ≤ 0),add_zero]

#print axioms left
#print axioms right
#print axioms early
#print axioms late
#print axioms integer
#print axioms through

end Graviterra.RealDegree.Bracket
end
