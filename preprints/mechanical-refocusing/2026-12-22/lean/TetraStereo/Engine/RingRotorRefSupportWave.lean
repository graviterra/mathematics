import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockWave

/-!
# Order and translation facts for scalar modes
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {n : ℕ} {w : Fin n → ℝ} {a : ∀ i, Clock.Wave (w i)}
    {I : Finset (Fin n)} {h t : ℝ}

variable {u : ℝ} (p : Clock.Wave u)

theorem reverse (h t : ℝ) : p.S (h-t) = p.S h * p.C t - p.C h * p.S t := by
  have m : Motion (fun x => u*x)
      (fun t => p.S h*p.C t - p.C h*p.S t)
      (fun t => p.S h*(u*p.S t) - p.C h*p.C t) := by
    refine ⟨fun t => ((p.dC t).const_mul _).sub ((p.dS t).const_mul _),fun t => ?_⟩
    convert (((p.dS t).const_mul u).const_mul (p.S h)).sub
      ((p.dC t).const_mul (p.C h)) using 1
    ring
  exact ((p.motion.reverse h).unique (by fun_prop) m
    (by simp [p.C0,p.S0]) (by simp [p.C0,p.S0]) t).1

theorem growing (hu : 0 ≤ u) (ht : 0 ≤ t) : 1 ≤ p.C t ∧ t ≤ p.S t := by
  have lo (s : ℝ) (hs : 0 ≤ s) : 1 ≤ p.C s := by
    have nn : 0 ≤ p.C s := by
      by_contra! bad
      obtain ⟨x,hx,e⟩ := intermediate_value_Icc' hs p.cc.continuousOn
        (show (0:ℝ) ∈ Icc (p.C s) (p.C 0) from ⟨bad.le,by simp [p.C0]⟩)
      have eq := p.law x
      rw [e] at eq
      nlinarith [mul_nonneg hu (sq_nonneg (p.S x))]
    nlinarith [p.law s,mul_nonneg hu (sq_nonneg (p.S s))]
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => p.dS x) (p.cc.intervalIntegrable 0 t)
  rw [p.S0,sub_zero] at v
  refine ⟨lo t ht,?_⟩
  have e := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
    (intervalIntegrable_const (c := (1:ℝ)))
    (p.cc.intervalIntegrable _ _) (fun x hx => lo x hx.1)
  simpa [v] using e

theorem bounded (hu : u < 0) (ht : 0 < t) (ns : p.S t ≠ 0) :
    |p.C t * p.S t| < t := by
  have small (x : ℝ) : |p.C x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [p.law x,mul_nonpos_of_nonpos_of_nonneg hu.le (sq_nonneg (p.S x))]
  have strict : |p.C t| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [p.law t,mul_neg_of_neg_of_pos hu (sq_pos_of_ne_zero ns)]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := p.C) (a := 0) (b := t) (C := 1) (fun x _ => by simpa using small x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.dS x)
    (p.cc.intervalIntegrable 0 t),p.S0,sub_zero,sub_zero,one_mul,abs_of_pos ht,
    Real.norm_eq_abs] at e
  rw [abs_mul]
  exact (mul_lt_of_lt_one_left (abs_pos.mpr ns) strict).trans_le e

assert_kernel_only reverse
assert_kernel_only growing
assert_kernel_only bounded

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
