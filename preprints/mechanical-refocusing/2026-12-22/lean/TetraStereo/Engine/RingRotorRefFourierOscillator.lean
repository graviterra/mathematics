import TetraStereo.Engine.RingRotorRefFourierResponse

/-!
# Forced 4-to-5 oscillation along a full angular circuit
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

def wave (n : ℕ) (t : ℝ) := cos t ^ n

def slope (n : ℕ) (t : ℝ) := (n:ℝ)*cos t^(n-1)*(-sin t)

theorem wave_deriv (n : ℕ) (t : ℝ) : HasDerivAt (wave n) (slope n t) t :=
  (hasDerivAt_cos t).pow n

theorem slope_deriv (n : ℕ) (t : ℝ) : HasDerivAt (slope (n+2))
    (((n:ℝ)+2)*(n+1)*wave n t - (n+2:ℝ)^2 * wave (n+2) t) t := by
  have e := (((hasDerivAt_cos t).pow (n+1)).const_mul (n+2:ℝ)).mul (hasDerivAt_sin t).neg
  unfold wave slope
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel] at e ⊢
  convert e using 1
  simp only [Pi.neg_apply, Pi.pow_apply,pow_succ]
  linear_combination -((n:ℝ)+2)*(n+1)*cos t^n * sin_sq_add_cos_sq t

private theorem homogeneous (u v : ℝ → ℝ)
    (a : ∀ t, HasDerivAt u (v t / 4) t)
    (b : ∀ t, HasDerivAt v (-25*u t / 4) t)
    (p : u (2*π) = u 0) (q : v (2*π) = v 0) : u 0 = 0 ∧ v 0 = 0 := by
  let f (t : ℝ) := u 0 * cos (5/4*t) + v 0 / 5 * sin (5/4*t)
  let g (t : ℝ) := -5/4 * u 0 * sin (5/4*t) + v 0 / 4 * cos (5/4*t)
  have m : Motion (fun x => -25/16*x) u (fun t => v t /4) := by
    refine ⟨a, fun t => ?_⟩
    convert (b t).div_const 4 using 1
    ring
  have l : Motion (fun x => -25/16*x) f g := by
    have h (t : ℝ) : HasDerivAt (fun t : ℝ => 5/4*t) (5/4) t := by
      simpa using (hasDerivAt_id' t).const_mul (5/4:ℝ)
    constructor
    · intro t
      convert (((h t).cos.const_mul (u 0)).add ((h t).sin.const_mul (v 0 / 5))) using 1
      unfold g; ring
    · intro t
      convert (((h t).sin.const_mul (-5/4*u 0)).add ((h t).cos.const_mul (v 0 /4))) using 1
      unfold f; ring
  have h := m.unique (by fun_prop) l (by simp [f]) (by simp [g]) (2*π)
  rw [p,q] at h
  simp only [f,g,show (5:ℝ)/4*(2*π)= π/2+2*π by ring,Real.cos_add_two_pi,
    Real.sin_add_two_pi,Real.sin_pi_div_two,Real.cos_pi_div_two] at h
  constructor <;> linarith [h.1,h.2]

/-- The recurrence computes the unique initial velocity forced by
periodicity. No sign or nonvanishing assumption is made on the response. -/
theorem initial (j : ℕ) (K : ℝ) (u v : ℝ → ℝ)
    (a : ∀ t, HasDerivAt u (v t / 4) t)
    (b : ∀ t, HasDerivAt v ((-25*u t - K*slope (2*j+1) t) / 4) t)
    (p : u (2*π) = u 0) (q : v (2*π) = v 0) :
    u 0 = 0 ∧ v 0 = 4*K*R j := by
  induction j generalizing K u v with
  | zero =>
    have h := homogeneous (fun t => u t - K/9*sin t)
      (fun t => v t - 4*K/9*cos t)
      (fun t => by convert (a t).sub ((hasDerivAt_sin t).const_mul (K/9)) using 1; ring)
      (fun t => by
        convert (b t).sub ((hasDerivAt_cos t).const_mul (4*K/9)) using 1
        norm_num [slope]; ring)
      (by simp [p]) (by simp [q])
    simp [R] at h ⊢
    exact ⟨h.1,by linarith [h.2]⟩
  | succ j ih =>
    let n := 2*j+1
    let m : ℝ := 2*j+3
    let D : ℝ := 16*m^2-25
    let c := K/D
    have hm : 3 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd : 0 < D := by unfold D; nlinarith
    have hc : c*D = K := div_mul_cancel₀ _ hd.ne'
    have he : (n:ℝ)+2 = m := by unfold n m; push_cast; ring
    have he' : (n:ℝ)+1 = m-1 := by linarith
    let f := fun t => m*(m-1)*wave n t - m^2*wave (n+2) t
    have h := ih (16*c*m*(m-1)) (fun t => u t - c*slope (n+2) t)
      (fun t => v t - 4*c*f t)
      (fun t => by
        have z := slope_deriv n t
        rw [he,he'] at z
        convert (a t).sub (z.const_mul c) using 1
        unfold f; ring)
      (fun t => by
        have z := ((wave_deriv n t).const_mul (m*(m-1))).sub
          ((wave_deriv (n+2) t).const_mul (m^2))
        convert (b t).sub (z.const_mul (4*c)) using 1
        rw [show 2*(j+1)+1=n+2 by unfold n; omega]
        unfold D at hc
        linear_combination -slope (n+2) t / 4 * hc)
      (by simp [p,slope]) (by simp [q,f,wave])
    simp only [f,wave,slope,cos_zero,one_pow,sin_zero,neg_zero,mul_zero,sub_zero] at h
    refine ⟨h.1,?_⟩
    rw [R_step]
    change v 0 = 4*K*((16*m*(m-1)*R j - m)/D)
    rw [show 4*K*((16*m*(m-1)*R j - m)/D) = 4*c*(16*m*(m-1)*R j - m)
      by unfold c; ring]
    linear_combination h.2

assert_kernel_only initial
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
