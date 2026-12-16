import TetraStereo.Combinatorics.UniversalRecoverTraffic
import Mathlib.Analysis.Fourier.ZMod

/-! # Fourier energy of the pooled return counts -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic

open Finset ZMod AddChar
variable {n : ℕ} [NeZero n]

def signal (w : ZMod n → Bool) (a : ZMod n) : ℂ := if w a then 1 else -1

noncomputable def power (w : ZMod n → Bool) (k : ZMod n) : ℂ :=
  dft (signal w) k * dft (signal w) (-k)

private theorem inversion (f : ZMod n → ℂ) (x : ZMod n) :
    ∑ k, stdAddChar (x*k) * dft f k = (n : ℂ) * f x := by
  have h := congrFun (dft_dft f) (-x)
  rw [dft_apply] at h
  simpa only [mul_neg,neg_neg,smul_eq_mul,mul_comm _ x] using h

theorem correlation (f : ZMod n → ℂ) (x : ZMod n) :
    (n : ℂ) * ∑ a, f a * f (a+x) =
      ∑ k, stdAddChar (x*k) * (dft f k * dft f (-k)) := by
  calc
    _ = ∑ a, ∑ k, (stdAddChar (x*k) * dft f k) * (stdAddChar (a*k) * f a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [mul_left_comm,← inversion,mul_sum]
      apply sum_congr rfl
      intro k _
      rw [add_mul,map_add_eq_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum,mul_assoc,dft_apply f (-k)]
      simp only [mul_neg,neg_neg,smul_eq_mul]

/-- A real sign signal makes the opposite-frequency product the
ordinary squared modulus. -/
theorem power_normSq (w : ZMod n → Bool) (k : ZMod n) :
    power w k = (Complex.normSq (dft (signal w) k) : ℂ) := by
  have hr : 0 < ringChar (ZMod n) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos n
  have conj : dft (signal w) (-k) = (starRingEnd ℂ) (dft (signal w) k) := by
    rw [dft_apply,dft_apply,map_sum]
    apply sum_congr rfl
    intro a _
    simp only [smul_eq_mul,map_mul,starComp_apply hr,inv_apply,mul_neg,neg_neg]
    cases h : w a <;> simp [signal,h]
  rw [power,conj,Complex.mul_conj]

private theorem orth (t k : ZMod n) :
    ∑ d : ZMod n, stdAddChar (t*d*k) = if t*k = 0 then (n : ℂ) else 0 := by
  have e (d : ZMod n) : t*d*k = d*(t*k) := by ring
  simp only [e]
  simpa only [ZMod.card,Nat.cast_ite,Nat.cast_zero] using sum_mulShift (t*k) (isPrimitive_stdAddChar n)

/-- Summation over displacements retains the frequencies killed by t.
The identity holds for arbitrary complex signals, using the bilinear
opposite-frequency product. -/
theorem pooled_correlation (f : ZMod n → ℂ) (t : ZMod n) :
    (∑ d, ∑ a, f a * f (a+t*d)) =
      ∑ k, if t*k = 0 then dft f k * dft f (-k) else 0 := by
  apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 from NeZero.ne _)
  rw [mul_sum,mul_sum]
  simp_rw [correlation f]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul,orth]
  split <;> simp

omit [NeZero n] in
private theorem sign_product (w : ZMod n → Bool) (a b : ZMod n) :
    signal w a * signal w b = 1 - 2 * ((if w a ≠ w b then 1 else 0 : ℕ) : ℂ) := by
  cases h : w a <;> cases e : w b <;> norm_num [signal,h,e]

theorem spread_fourier (w : ZMod n → Bool) (t : ℕ) :
    (n : ℂ)^2 - 2 * (spread w t : ℂ) =
      ∑ k : ZMod n, if (t : ZMod n)*k = 0 then power w k else 0 := by
  unfold power
  rw [← pooled_correlation]
  simp only [sign_product,sum_sub_distrib,← mul_sum,spread,Nat.cast_sum,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem traffic_fourier (w : ZMod n → Bool) (t : ℕ) :
    (n : ℂ)^2 - 2 * (unfoldCounts (traffic w) t : ℂ) =
      ∑ k : ZMod n, if (t : ZMod n)*k = 0 then power w k else 0 := by
  rw [read_spread,spread_fourier]

assert_kernel_only correlation
assert_kernel_only power_normSq
assert_kernel_only pooled_correlation
assert_kernel_only spread_fourier
assert_kernel_only traffic_fourier
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
