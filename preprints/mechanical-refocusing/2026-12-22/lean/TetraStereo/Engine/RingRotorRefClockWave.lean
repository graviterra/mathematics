import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadialEigen

/-!
# A single scalar calculation for all three signs of the linearization

The identity C² − w S² = 1 allows the radial cubic response and
the third harmonic to be computed without splitting into trigonometric,
affine and hyperbolic solutions.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Clock

open Set Filter MeasureTheory
open scoped Topology

variable {w j h t s : ℝ}

structure Wave (w : ℝ) where
  S : ℝ → ℝ
  C : ℝ → ℝ
  S0 : S 0 = 0
  C0 : C 0 = 1
  motion : Motion (fun x => w*x) S C

theorem wave_exists (w : ℝ) : Nonempty (Wave w) := by
  obtain ⟨q,p,q0,p0,ms⟩ := linear_response (w • ContinuousLinearMap.id ℝ ℝ) (1:ℝ)
  exact ⟨⟨q,p,q0,p0,ms⟩⟩

namespace Wave
variable (a : Wave w)

theorem dS (u : ℝ) : HasDerivAt a.S (a.C u) u := a.motion.position u
theorem dC (u : ℝ) : HasDerivAt a.C (w*a.S u) u := a.motion.velocity u
theorem cs : Continuous a.S := continuous_iff_continuousAt.mpr fun u => (a.dS u).continuousAt
theorem cc : Continuous a.C := continuous_iff_continuousAt.mpr fun u => (a.dC u).continuousAt

theorem law (u : ℝ) : a.C u ^ 2 - w*a.S u ^ 2 = 1 := by
  have der (t : ℝ) : HasDerivAt (fun x => a.C x ^ 2 - w*a.S x ^ 2) 0 t := by
    convert ((a.dC t).pow 2).sub (((a.dS t).pow 2).const_mul w) using 1
    norm_num
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (der t).differentiableAt)
    (fun t => (der t).deriv) u 0
  simpa only [a.C0,a.S0,one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using e

theorem zero_frequency (hw : w = 0) (t : ℝ) : a.S t = t := by
  subst w
  have test : Motion (fun x : ℝ => 0*x) (fun u => u) (fun _ => 1) :=
    ⟨fun u => hasDerivAt_id' u,fun u => by simp; exact hasDerivAt_const u _⟩
  exact (a.motion.unique (by fun_prop) test a.S0 a.C0 t).1

theorem fourth (t : ℝ) :
    (∫ u in (0:ℝ)..t, a.C u ^ 4) =
      (3*t + a.S t*a.C t*(2*a.C t ^ 2 + 3))/8 := by
  have der (v : ℝ) : HasDerivAt
      (fun u => (3*u + a.S u*a.C u*(2*a.C u ^ 2 + 3))/8) (a.C v ^ 4) v := by
    convert ((((hasDerivAt_id' v).const_mul 3).add
      (((a.dS v).mul (a.dC v)).mul ((((a.dC v).pow 2).const_mul 2).add_const 3))).div_const 8) using 1
    norm_num
    linear_combination (6*a.C v^2 + 3)/8 * a.law v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
    ((a.cc.pow 4).intervalIntegrable _ _)]
  simp [a.S0]

theorem mixed (t : ℝ) :
    (∫ u in (0:ℝ)..t, a.S u * a.C u ^ 3) = a.S t^2*(a.C t^2+1)/4 := by
  have der (v : ℝ) : HasDerivAt
      (fun u => a.S u^2*(a.C u^2+1)/4) (a.S v * a.C v ^ 3) v := by
    convert ((((a.dS v).pow 2).mul (((a.dC v).pow 2).add_const 1)).div_const 4) using 1
    norm_num
    linear_combination (a.S v * a.C v)/2 * a.law v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
    ((a.cs.mul (a.cc.pow 3)).intervalIntegrable _ _)]
  simp [a.S0]

theorem radial (t : ℝ) :
    a.C t * (∫ u in (0:ℝ)..t, a.S u * a.C u ^ 3) -
      a.S t * (∫ u in (0:ℝ)..t, a.C u ^ 4) =
      -(3*t*a.S t + a.S t^2*a.C t)/8 := by
  rw [a.fourth,a.mixed]
  ring

theorem returns (hs : 0 ≤ s) (hst : s < t) (hc : a.C t = a.C s)
    (he : 3*t*a.S t + a.S t^2*a.C t = 3*s*a.S s + a.S s^2*a.C s) :
    w ≠ 0 ∧ a.S t = 0 ∧ a.S s = 0 := by
  have ht := hs.trans hst.le
  have wn : w ≠ 0 := by
    intro hw
    have hx := a.dC
    have c (u) : a.C u = 1 := by
      have der (v : ℝ) : HasDerivAt a.C 0 v := by simpa [hw] using hx v
      exact (is_const_of_deriv_eq_zero (fun v => (der v).differentiableAt)
        (fun v => (der v).deriv) u 0).trans a.C0
    rw [c t,c s,a.zero_frequency hw,a.zero_frequency hw] at he
    nlinarith
  have sq : a.S t^2 = a.S s^2 := by
    apply mul_left_cancel₀ wn
    have p := a.law t
    rw [hc] at p
    linarith [a.law s]
  rw [hc,sq] at he
  have mul : t * a.S t = s * a.S s := by linarith
  have p := congrArg (fun u : ℝ => u^2) mul
  simp only [mul_pow,sq] at p
  have se := (mul_eq_zero.mp (show (t^2-s^2)*a.S s^2 = 0 by rw [sub_mul,p,sub_self])).resolve_left
    (by nlinarith)
  exact ⟨wn,eq_zero_of_pow_eq_zero (sq.trans se),eq_zero_of_pow_eq_zero se⟩

end Wave

assert_kernel_only Wave
assert_kernel_only wave_exists
assert_kernel_only Wave.dS
assert_kernel_only Wave.dC
assert_kernel_only Wave.cs
assert_kernel_only Wave.cc
assert_kernel_only Wave.law
assert_kernel_only Wave.zero_frequency
assert_kernel_only Wave.fourth
assert_kernel_only Wave.mixed
assert_kernel_only Wave.radial
assert_kernel_only Wave.returns

end TetraStereo.Engine.RingSaddle.Passage.Clock
end
