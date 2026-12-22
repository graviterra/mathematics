import TetraStereo.Engine.RingRotorRefFourierVariation

/-!
# Four trigonometric averages for the cubic correction
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff


structure Avg (f : ℝ → ℝ) (c : ℝ) : Prop where
  cont : Continuous f
  val : (∫ t in (0:ℝ)..2*π, f t) = 2*π*c

namespace Avg

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Avg (fun _ => a) a := by
  exact ⟨continuous_const,by simp [intervalIntegral.integral_const]⟩

theorem add (u : Avg f a) (v : Avg g b) : Avg (fun t => f t + g t) (a+b) := by
  refine ⟨u.cont.add v.cont,?_⟩
  rw [intervalIntegral.integral_add (u.cont.intervalIntegrable _ _) (v.cont.intervalIntegrable _ _),
    u.val,v.val,mul_add]

theorem mul (u : Avg f a) (k : ℝ) : Avg (fun t => k*f t) (k*a) := by
  refine ⟨continuous_const.mul u.cont,?_⟩
  rw [intervalIntegral.integral_const_mul,u.val]
  ring

theorem sin0 (n : ℕ) (x : ℝ) (hn : 0 < n := by decide) :
    Avg (fun t => sin (x+n*t)) 0 := by
  have d (t : ℝ) : HasDerivAt (fun u => cos (x+n*u)) (-(n:ℝ)*sin (x+n*t)) t := by
    convert ((((hasDerivAt_id' t).const_mul (n:ℝ)).const_add x).cos) using 1
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((show Continuous (fun t => -(n:ℝ)*sin (x+n*t)) by fun_prop).intervalIntegrable (0:ℝ) (2*π))
  rw [intervalIntegral.integral_const_mul,cos_add_nat_mul_two_pi,mul_zero,add_zero,sub_self] at e
  exact ⟨by fun_prop,by rw [mul_zero]; exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (by positivity))⟩

theorem cos0 (n : ℕ) (x : ℝ) (hn : 0 < n := by decide) :
    Avg (fun t => cos (x+n*t)) 0 := by
  have d (t : ℝ) : HasDerivAt (fun u => sin (x+n*u)) ((n:ℝ)*cos (x+n*t)) t := by
    convert ((((hasDerivAt_id' t).const_mul (n:ℝ)).const_add x).sin) using 1
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((show Continuous (fun t => (n:ℝ)*cos (x+n*t)) by fun_prop).intervalIntegrable (0:ℝ) (2*π))
  rw [intervalIntegral.integral_const_mul,sin_add_nat_mul_two_pi,mul_zero,add_zero,sub_self] at e
  exact ⟨by fun_prop,by rw [mul_zero]; exact (mul_eq_zero.mp e).resolve_left (by positivity)⟩

theorem cubic_q (x : ℝ) :
    Avg (fun t => sin (4*t) * cos (4*t+x)^3) (-3/8*sin x) := by
  have h := ((((sin0 8 x).mul 3).add (const (-3*sin x))).add
    ((sin0 16 (3*x)).add ((sin0 8 (3*x)).mul (-1)))).mul (1/8)
  convert h using 1
  · funext t
    norm_num only [Nat.cast_ofNat]
    rw [show x+8*t = (4*t+x)+4*t by ring,
      show 3*x+16*t = 3*(4*t+x)+4*t by ring,
      show 3*x+8*t = 3*(4*t+x)-4*t by ring]
    have a := Real.sin_sub (4*t+x) (4*t)
    rw [add_sub_cancel_left] at a
    rw [a,sin_add (4*t+x) (4*t),sin_add (3*(4*t+x)) (4*t),sin_sub (3*(4*t+x)) (4*t),cos_three_mul,sin_three_mul]
    ring
  · ring

theorem cubic_v (x : ℝ) :
    Avg (fun t => -4*cos (4*t) * cos (4*t+x)^3) (-3/2*cos x) := by
  have h := ((((cos0 8 x).mul 3).add (const (3*cos x))).add
    ((cos0 16 (3*x)).add (cos0 8 (3*x)))).mul (-1/2)
  convert h using 1
  · funext t
    norm_num only [Nat.cast_ofNat]
    rw [show x+8*t = (4*t+x)+4*t by ring,
      show 3*x+16*t = 3*(4*t+x)+4*t by ring,
      show 3*x+8*t = 3*(4*t+x)-4*t by ring]
    have a := Real.cos_sub (4*t+x) (4*t)
    rw [add_sub_cancel_left] at a
    rw [a,cos_add (4*t+x) (4*t),cos_add (3*(4*t+x)) (4*t),cos_sub (3*(4*t+x)) (4*t),cos_three_mul,sin_three_mul]
    ring
  · ring

theorem mixed_q (x : ℝ) :
    Avg (fun t => (12/25)*sin (5*t)^2 * cos (4*t+x)^2) (3/25) := by
  have h := (((const 1).add ((cos0 10 0).mul (-1))).add
    ((cos0 8 (2*x)).add (((cos0 18 (2*x)).add (cos0 2 (-2*x))).mul (-1/2)))).mul (3/25)
  convert h using 1
  · funext t
    norm_num only [Nat.cast_ofNat,zero_add]
    rw [show 10*t = 2*(5*t) by ring,
      show 2*x+8*t = 2*(4*t+x) by ring,
      show 2*x+18*t = 2*(5*t)+2*(4*t+x) by ring,
      show -2*x+2*t = 2*(5*t)-2*(4*t+x) by ring]
    rw [cos_add (2*(5*t)),cos_sub (2*(5*t))]
    simp only [Real.cos_two_mul (4*t+x), show cos (2*(5*t)) = 1 - 2*sin (5*t)^2 by
      rw [cos_two_mul']; linarith [sin_sq_add_cos_sq (5*t)]]
    ring
  · ring

theorem mixed_v (x : ℝ) :
    Avg (fun t => (-12/5)*sin (5*t)*cos (5*t) * cos (4*t+x)^2) 0 := by
  have h := ((sin0 10 0).add (((sin0 18 (2*x)).add (sin0 2 (-2*x))).mul (1/2))).mul (-3/5)
  convert h using 1
  · funext t
    norm_num only [Nat.cast_ofNat,zero_add]
    rw [show 10*t = 2*(5*t) by ring,
      show 2*x+18*t = 2*(5*t)+2*(4*t+x) by ring,
      show -2*x+2*t = 2*(5*t)-2*(4*t+x) by ring]
    rw [sin_add,sin_sub]
    simp only [Real.cos_two_mul (4*t+x), Real.sin_two_mul (5*t)]
    ring
  · ring

assert_kernel_only cubic_q
assert_kernel_only cubic_v
assert_kernel_only mixed_q
assert_kernel_only mixed_v
end Avg
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
