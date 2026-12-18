import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized two-level error for the weighted 13-dimensional exterior
model. Degree one costs at most two units in raw dimension. Higher degrees
cost at most nine per basis vector. The exact mass of these degrees is
handled before passing to a uniform bound. -/

namespace Graviterra.RareBound

noncomputable section

/-- Probability that at least one of four directions is selected. -/
def q (p : ℝ) : ℝ := 1-(1-p)^4

/-- Probability of degree at least two in thirteen directions. -/
def tail (p : ℝ) : ℝ := 1-(1-p)^13-13*p*(1-p)^12

def bound (p : ℝ) : ℝ :=
  (2*p*(1-p)^12 + 9*tail p)/(q p*(1-q p))

/-- Adding a direction increases the tail by precisely the mass of a new
selection together with exactly one old selection. -/
theorem tailEstimate (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    1-(1-p)^(n+1)-((n:ℝ)+1)*p*(1-p)^n ≤ n*((n:ℝ)+1)/2*p^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (1-p)^n ≤ 1 :=
      pow_le_one₀ (by linarith : 0 ≤ 1-p) (by linarith : 1-p ≤ 1)
    have h := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ ((n:ℝ)+1)*p^2 by positivity)
    rw [Nat.cast_succ, pow_succ (1-p) (n+1), pow_succ (1-p) n]
    rw [pow_succ (1-p) n] at ih
    linarith only [h, ih]

theorem tailBound (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    tail p ≤ 78*p^2 := by
  have h := tailEstimate p hp hp' 12
  norm_num at h
  unfold tail
  linarith only [h]

theorem variance (p : ℝ) (hp : 0 < p) (hs : p ≤ 1/14) :
    2*p ≤ q p*(1-q p) ∧ 4*p*(1-p)^12 ≤ q p*(1-q p) := by
  have ha : 0 ≤ 1-p := by linarith
  have hu : 1-p ≤ 1 := by linarith
  have hq : 4*p*(1-p)^3 ≤ q p := by
    have h : 0 ≤ p^2*(1+2*(1-p)+3*(1-p)^2) := by positivity
    unfold q
    linarith only [h]
  have hd : 4*p*(1-p)^7 ≤ q p*(1-q p) := by
    calc
      _ = 4*p*(1-p)^3 * (1-p)^4 := by ring
      _ ≤ q p * (1-p)^4 := mul_le_mul_of_nonneg_right hq (pow_nonneg ha _)
      _ = _ := by unfold q; ring
  constructor
  · have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) 7
    norm_num [← sub_eq_add_neg] at hb
    have hl : 1/2 ≤ (1-p)^7 := by linarith
    have hw := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*p by positivity)
    linarith only [hw,hd]
  · have hl : (1-p)^12 ≤ (1-p)^7 := pow_le_pow_of_le_one ha hu (by decide)
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hd

theorem polynomialBound (p : ℝ) (hp : 0 < p) (hs : p ≤ 1/14) :
    (2*p*(1-p)^12 + 702*p^2)/(q p*(1-q p)) ≤ 1/2 + 351*p := by
  obtain ⟨hd, hfirst⟩ := variance p hp hs
  have hv : 0 < q p * (1-q p) := lt_of_lt_of_le (by positivity) hd
  rw [div_le_iff₀ hv]
  have hextra := mul_le_mul_of_nonneg_left hd (show 0 ≤ 351*p by positivity)
  linarith only [hfirst,hextra]

theorem rareBound (m : ℕ) (hm : 14 ≤ m) :
    bound (1/m) ≤ 1/2 + 351/m := by
  have h : (14:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 0 < (m:ℝ) := by linarith
  have hp : (0:ℝ) < 1/m := by positivity
  have hs : (1:ℝ)/m ≤ 1/14 := one_div_le_one_div_of_le (by norm_num) h
  have ht := tailBound _ hp.le (by linarith)
  have hd := (variance _ hp hs).1
  unfold bound
  refine le_trans (b := (2*((1:ℝ)/m)*(1-1/m)^12 + 702*(1/m)^2)/
    (q (1/m)*(1-q (1/m)))) ?_ ?_
  · exact div_le_div_of_nonneg_right (by linarith only [ht]) (by linarith)
  · have hx := polynomialBound _ hp hs
    simpa only [mul_one_div] using hx

/-- For each tolerance all sufficiently large integer multiplicities work. -/
theorem approach (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, 14 ≤ M ∧ ∀ m : ℕ, M ≤ m → bound (1/m) < 1/2 + ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (351 / ε)
  refine ⟨max 14 N, le_max_left _ _, ?_⟩
  intro m hm
  have hl := (le_max_left 14 N).trans hm
  have hn := (le_max_right 14 N).trans hm
  have h : (14:ℝ) ≤ m := by exact_mod_cast hl
  have ht : (351:ℝ)/ε < m := hN.trans_le (by exact_mod_cast hn)
  apply lt_of_le_of_lt (rareBound m hl)
  apply add_lt_add_right
  rw [div_lt_iff₀ (by linarith : 0 < (m:ℝ)), mul_comm]
  exact (div_lt_iff₀ he).mp ht

#print axioms variance
#print axioms rareBound
#print axioms approach
end
end Graviterra.RareBound
