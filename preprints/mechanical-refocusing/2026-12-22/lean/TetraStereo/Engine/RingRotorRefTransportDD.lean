import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransport

/-! # Finite divided differences and alternating atomic weights -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

def dd (x : ℕ → ℝ) (i : ℕ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  match n with
  | 0 => f i
  | d+1 => (dd x (i+1) d f - dd x i d f) / (x (i+(d+1)) - x i)

variable {x : ℕ → ℝ} (hx : StrictMono x)
include hx

theorem span_pos (i d : ℕ) : 0 < x (i+(d+1)) - x i := sub_pos.mpr (hx (by omega))

theorem dd_mul (i d : ℕ) (f : ℕ → ℝ) :
    dd x i (d+1) (fun j => x j * f j) = dd x (i+1) d f + x i * dd x i (d+1) f := by
  induction d generalizing i with
  | zero =>
    simp only [dd]
    have e := (span_pos hx i 0).ne'
    field_simp
    ring
  | succ d ih =>
    have e := (span_pos hx i (d+1)).ne'
    rw [dd,ih,ih,show dd x i (d+1+1) f = (dd x (i+1) (d+1) f - dd x i (d+1) f) / (x (i+(d+1+1)) - x i) by rw [dd],div_eq_iff e]
    have id' := (div_eq_iff (span_pos hx (i+1) d).ne').mp
      (show dd x (i+1) (d+1) f = (dd x (i+1+1) d f - dd x (i+1) d f) / (x (i+1+(d+1)) - x (i+1)) by rw [dd]).symm
    rw [show i+1+(d+1) = i+(d+1+1) by omega] at id'
    rw [add_mul,mul_assoc (x i),div_mul_cancel₀ _ e]
    linear_combination id'

theorem dd_monomial (i n j : ℕ) (hj : j ≤ n) :
    dd x i n (fun a => x a^j) = if j = n then 1 else 0 := by
  induction n generalizing i j with
  | zero =>
    have : j = 0 := by omega
    simp [this,dd]
  | succ n ih =>
    by_cases h : j ≤ n
    · rw [dd,ih _ _ h,ih _ _ h,sub_self,zero_div,if_neg (by omega)]
    have e : j = n+1 := by omega
    subst j
    have low : dd x i (n+1) (fun a => x a^n) = 0 := by
      rw [dd,ih _ _ le_rfl,ih _ _ le_rfl,sub_self,zero_div]
    simp only [pow_succ',dd_mul hx,low,ih _ _ le_rfl,if_true,mul_zero,add_zero]

def weight (x : ℕ → ℝ) (i n j : ℕ) := dd x i n fun a => if a = j then 1 else 0

omit hx in
theorem dd_const (x : ℕ → ℝ) (i d : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (he : ∀ a, i ≤ a → a ≤ i+(d+1) → f a = c) : dd x i (d+1) f = 0 := by
  induction d generalizing i with
  | zero => simp [dd,he _ (by omega : i ≤ i+1) le_rfl,he i le_rfl (by omega)]
  | succ n ih =>
    rw [dd,ih (i+1) (fun a h g => he a (by omega) (by omega)),
      ih i (fun a h g => he a h (by omega)),sub_self,zero_div]

omit hx in
theorem weight_zero (x : ℕ → ℝ) (i n j : ℕ) (h : j < i ∨ i+n < j) : weight x i n j = 0 := by
  cases n with
  | zero => simp [weight,dd,show i ≠ j by omega]
  | succ n =>
    exact dd_const _ _ _ _ 0 fun a ha hb => if_neg (by omega)

theorem weight_pos (i n j : ℕ) (h : i ≤ j) (g : j ≤ i+n) :
    0 < (-1:ℝ)^(i+n-j) * weight x i n j := by
  induction n generalizing i with
  | zero =>
    have : i = j := by omega
    simp [this,weight,dd]
  | succ n ih =>
    have f : weight x i (n+1) j =
        (weight x (i+1) n j - weight x i n j) / (x (i+(n+1)) - x i) := by
      simp only [weight,dd]
    rw [f,← mul_div_assoc,mul_sub]
    apply div_pos _ (span_pos hx _ _)
    have l : j ≤ i+n → (-1:ℝ)^(i+(n+1)-j) * weight x i n j < 0 := by
      intro he
      rw [show i+(n+1)-j = i+n-j+1 by omega,pow_succ,mul_neg_one,neg_mul]
      exact neg_neg_of_pos (ih i h he)
    have r : i < j → 0 < (-1:ℝ)^(i+(n+1)-j) * weight x (i+1) n j := by
      intro he
      rw [show i+(n+1) = i+1+n by omega]
      exact ih _ he (by omega)
    by_cases hj : j ≤ i+n
    · by_cases h' : i < j
      · exact sub_pos.mpr ((l hj).trans (r h'))
      rw [weight_zero _ (i+1) n j (by omega),mul_zero]
      exact sub_pos.mpr (l hj)
    rw [weight_zero _ i n j (by omega),mul_zero,sub_zero]
    exact r (by omega)

omit hx in
theorem weights_sum (x : ℕ → ℝ) (i n : ℕ) (f : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ j, i ≤ j → j ≤ i+n → j ∈ s) :
    ∑ j ∈ s, weight x i n j * f j = dd x i n f := by
  induction n generalizing i with
  | zero => simp [weight,dd,hs i le_rfl (by omega)]
  | succ n ih =>
    have e : ∀ j, weight x i (n+1) j * f j =
        (weight x (i+1) n j * f j - weight x i n j * f j) / (x (i+(n+1)) - x i) := by
      intro j
      simp only [weight,dd]
      ring
    simp only [e]
    rw [← Finset.sum_div,Finset.sum_sub_distrib,ih _ (fun j h g => hs j (by omega) (by omega)),
      ih _ (fun j h g => hs j h (by omega)),dd]

assert_kernel_only dd_monomial
assert_kernel_only weight_pos
assert_kernel_only weights_sum
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
