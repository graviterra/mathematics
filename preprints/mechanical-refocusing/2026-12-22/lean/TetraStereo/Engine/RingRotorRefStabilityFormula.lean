import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityRow

/-! # The actual scalar differential has a triangular dependence on raw moments -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

theorem Row.formula (q : Row P) (he : Valid J I e) (hh : H.toLinearMap.IsSymmetric)
    (hp : near I e H = P) (ht : 0 < h) (j : ℕ) :
    q.sample (splitField I e H hh).complete h j =
      (∑ i, q.matrix J h j i * mom I e i j) + q.bias J h j (data I e j) := by
  have a := splitField I e H hh
  have af := mixed_analytic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have c := mixed_cubic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  let M := data I e j
  have b := complete P J j M
  have ag : AnalyticOnNhd ℝ (aux P J j M) univ :=
    (fixed_parameter (aux_smooth P J j) M).analyticOnNhd
  have g0 : aux P J j M 0 = 0 := by simp [aux,term]
  have eqx : fderiv ℝ (aux P J j M) 0 q.x = q.l • q.x := by rw [derivative,q.ex]
  have eqg : fderiv ℝ (aux P J j M) 0 q.z = q.w • q.z := by rw [derivative,q.ez]
  have eqz : fderiv ℝ (field I e H) 0 q.z = q.w • q.z :=
    (DFunLike.congr_fun (c.derivative a.regular) q.z).trans (by change near I e H q.z = _; rw [hp,q.ez])
  have dh (s : ℝ) (x : X) :
      defect J I e H j 0 (s • x) = s^(2*(j+1)+1) • defect J I e H j 0 x := by
    rw [top he,top he,term_smul]
  obtain ⟨_,lim⟩ := Radial.cross_limit a b af ag c.still g0 ht.ne'
    (even_two_mul (j+1)) (by omega) (smooth_defect J I e H j)
    (expansion he hp j) dh q.x q.z q.l q.w eqx eqz eqg q.a q.S0 q.C0 q.b q.R0 q.B0
  simp only [abs_of_pos ht,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    real_inner_smul_right,inner_sub_right,top_entry he] at lim
  have D : q.sample a.complete h j - q.sample b h j = q.integral h j *
      ∑ i, coeff j * mom I e i j * entry j (J i) q.x q.z :=
    take_coeff (analytic_signal af a.complete h q.x q.z (q.v h))
      (analytic_signal ag b h q.x q.z (q.v h)) (by omega : 0 < 2*(j+1)) lim
  apply sub_eq_iff_eq_add.mp
  refine D.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold matrix scale weight
  ring

assert_kernel_only Row.formula
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
