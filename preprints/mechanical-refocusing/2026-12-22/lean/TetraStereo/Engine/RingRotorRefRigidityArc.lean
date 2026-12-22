import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityFixed

/-! # The sharp antipodal inequality on a single orbit segment -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

open Real
variable {τ ν : ℝ} {q p : ℝ → X}

private theorem cross_term {y v : ℝ → X}
    (d : ∀ t, HasDerivAt q (p t) t)
    (dy : ∀ t, HasDerivAt y (v t) t)
    (dv : ∀ t, HasDerivAt v ((-ν^2) • y t) t) (t : ℝ) :
    HasDerivAt (fun t => ⟪v t,(2:ℝ) • q t - y t⟫_ℝ)
      ((‖p t‖^2 - ν^2 * ‖q t‖^2) - (‖p t - v t‖^2 - ν^2 * ‖q t - y t‖^2)) t := by
  have k := (dv t).inner ℝ (((d t).const_smul (2:ℝ)).sub (dy t))
  convert k using 1
  simp only [Pi.sub_apply,Pi.smul_apply]
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm (p t) (v t), real_inner_comm (q t) (y t)]
  ring

/-- Subtract the half cosine with the same endpoints. Its cross term
is an exact derivative, so the fixed-end inequality gives the sharp constant. -/
theorem arc (ht : 0 < τ) (hn : 0 < ν) (hs : ν*τ = π)
    (d : ∀ t, HasDerivAt q (p t) t) (cp : Continuous p) (he : q τ = -q 0) :
    ν^2 * (∫ t in (0:ℝ)..τ, ‖q t‖^2) ≤ ∫ t in (0:ℝ)..τ, ‖p t‖^2 := by
  let y := fun t : ℝ => cos (ν*t) • q 0
  let v := fun t : ℝ => (-ν * sin (ν*t)) • q 0
  have ds (t : ℝ) : HasDerivAt (fun t => ν*t) ν t := by
    simpa using (hasDerivAt_id' t).const_mul ν
  have dy (t : ℝ) : HasDerivAt y (v t) t := by
    convert (ds t).cos.smul_const (q 0) using 1
    unfold v
    congr 1
    ring
  have dv (t : ℝ) : HasDerivAt v ((-ν^2) • y t) t := by
    convert ((ds t).sin.const_mul (-ν)).smul_const (q 0) using 1
    unfold y
    rw [smul_smul]
    congr 1
    ring
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  have le := fixed_end (q := fun t => q t - y t) (p := fun t => p t - v t)
    ht hn hs (fun t => (d t).sub (dy t)) (cp.sub cv)
    (by simp [y]) (by simp [y,he,hs])
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => cross_term d dy dv t)
    (a := 0) (b := τ) (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [v,mul_zero,sin_zero,hs,sin_pi,zero_smul,inner_zero_left,sub_zero] at k
  change (∫ t in (0:ℝ)..τ, (‖p t‖^2 - ν^2 * ‖q t‖^2) -
    (‖p t - v t‖^2 - ν^2 * ‖q t - y t‖^2)) = 0 at k
  rw [intervalIntegral.integral_sub _ _, intervalIntegral.integral_sub _ _,
    intervalIntegral.integral_sub _ _, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at k
  · linarith only [le,k]
  all_goals apply Continuous.intervalIntegrable; fun_prop

assert_kernel_only arc

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
