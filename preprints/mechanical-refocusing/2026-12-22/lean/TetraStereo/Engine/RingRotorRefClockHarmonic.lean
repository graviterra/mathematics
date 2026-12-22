import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockWave

/-!
# Cubic velocity on a common linear return

Orthogonality removes every frequency except the fundamental and
the third harmonic. Both surviving integrals scale linearly in time.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Clock

open Set Filter MeasureTheory
open scoped Topology

variable {w j h t s : ℝ}

namespace Wave
variable (a : Wave w) (b : Wave j)

def triple : Wave (9*w) where
  S u := (4*a.C u^2-1)*a.S u/3
  C u := 4*a.C u^3-3*a.C u
  S0 := by simp [a.S0]
  C0 := by norm_num [a.C0]
  motion := by
    constructor
    · intro u
      convert ((((((a.dC u).pow 2).const_mul 4).sub_const 1).mul (a.dS u)).div_const 3) using 1
      norm_num
      linear_combination (8*a.C u/3) * a.law u
    · intro u
      convert (((a.dC u).pow 3).const_mul 4).sub ((a.dC u).const_mul 3) using 1
      norm_num
      ring

theorem orthogonal (ha : a.S t = 0) (hb : b.S t = 0) :
    (∫ u in (0:ℝ)..t, b.C u * a.C u) = if j = w then t/2 else 0 := by
  split_ifs with eq
  · subst j
    have same (u) : b.C u = a.C u := (b.motion.unique (by fun_prop) a.motion
      (b.S0.trans a.S0.symm) (b.C0.trans a.C0.symm) u).2
    have der (v : ℝ) : HasDerivAt (fun u => (u+a.S u*a.C u)/2) (b.C v*a.C v) v := by
      rw [same]
      convert (((hasDerivAt_id' v).add ((a.dS v).mul (a.dC v))).div_const 2) using 1
      linear_combination 1/2 * a.law v
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
      ((b.cc.mul a.cc).intervalIntegrable _ _)]
    simp [ha,a.S0]
  · have der (v : ℝ) : HasDerivAt (fun u => j*b.S u*a.C u - b.C u*(w*a.S u))
        ((j-w)*(b.C v*a.C v)) v := by
      convert (((b.dS v).const_mul j).mul (a.dC v)).sub
        ((b.dC v).mul ((a.dS v).const_mul w)) using 1
      ring
    apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
    rw [mul_zero,← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
        ((continuous_const.mul (b.cc.mul a.cc)).intervalIntegrable _ _)]
    simp [ha,hb,a.S0,b.S0]

def factor (w j : ℝ) : ℝ := ((if j = 9*w then 1 else 0) + 3*(if j = w then 1 else 0))/8

theorem harmonic (ha : a.S t = 0) (hb : b.S t = 0) :
    (∫ u in (0:ℝ)..t, b.C u * a.C u ^ 3) = t * factor w j := by
  have h3 : a.triple.S t = 0 := by simp [triple,ha]
  have eq : (fun u => b.C u * a.C u ^ 3) =
      fun u => (1/4:ℝ)*(b.C u * a.triple.C u) + (3/4:ℝ)*(b.C u * a.C u) := by
    funext u
    simp only [triple]
    ring
  have c1 : Continuous (fun u => (1/4:ℝ)*(b.C u * a.triple.C u)) :=
    continuous_const.mul (b.cc.mul a.triple.cc)
  have c2 : Continuous (fun u => (3/4:ℝ)*(b.C u * a.C u)) :=
    continuous_const.mul (b.cc.mul a.cc)
  rw [eq,intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    a.triple.orthogonal b h3 hb,a.orthogonal b ha hb,factor]
  split_ifs <;> ring

theorem factor_self (w : ℝ) : 0 < factor w w := by
  simp only [factor,if_true]
  split_ifs <;> norm_num

end Wave

assert_kernel_only Wave.triple
assert_kernel_only Wave.orthogonal
assert_kernel_only Wave.factor
assert_kernel_only Wave.harmonic
assert_kernel_only Wave.factor_self

end TetraStereo.Engine.RingSaddle.Passage.Clock
end
