import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalResult

/-!
# Exact trapezoidal remainder on a chord

The two endpoint derivatives suffice up to a cubic error in the
chord length. A continuous trilinear coefficient gives the leading
error when the chord itself has order three.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Q R : E → Y}

abbrev Third (E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  E →L[ℝ] E →L[ℝ] E →L[ℝ] Y

scoped instance secondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] Y) (σ₁₂ := RingHom.id ℝ)

scoped instance secondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := E →L[ℝ] Y) (σ₁₂ := RingHom.id ℝ)

scoped instance thirdGroup : NormedAddCommGroup (Third E Y) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] E →L[ℝ] Y) (σ₁₂ := RingHom.id ℝ)

scoped instance thirdSpace : NormedSpace ℝ (Third E Y) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := E →L[ℝ] E →L[ℝ] Y) (σ₁₂ := RingHom.id ℝ)

def integrand (Q : E → Y) (p : E × E) (t : ℝ) : Third E Y :=
  (t^2-t) • fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (p.1 + t • p.2)

def error (Q : E → Y) (p : E × E) : Third E Y :=
  ∫ t in (0:ℝ)..1, integrand Q p t

theorem integrand_cont (hq : ContDiff ℝ ∞ Q) :
    Continuous (Function.uncurry (integrand Q)) := by
  have h₁ := (contDiff_infty_iff_fderiv.mp hq).2
  have h₂ := (contDiff_infty_iff_fderiv.mp h₁).2
  have h₃ := (contDiff_infty_iff_fderiv.mp h₂).2
  exact ((continuous_snd.pow 2).sub continuous_snd).smul
    (h₃.continuous.comp (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)))

theorem error_cont [CompleteSpace Y] (hq : ContDiff ℝ ∞ Q) : Continuous (error Q) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := integrand Q)
  exact integrand_cont hq

theorem error_eq (hj : MatchAt 3 Q R) : error Q 0 = error R 0 := by
  have h : fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) 0 = fderiv ℝ (fderiv ℝ (fderiv ℝ R)) 0 := by
    have a := jet_fderiv_eq (n := 2) hj
    have b := jet_fderiv_eq (n := 1) a
    have c := jet_fderiv_eq (n := 0) b
    simpa only [iteratedFDeriv_zero_apply] using congrArg
      (fun B : E [×0]→L[ℝ] Third E Y => B 0) (c _ le_rfl)
  rw [error,error]
  apply intervalIntegral.integral_congr
  intro t _
  simp [integrand,h]

def primitive (Q : E → Y) (x d : E) (t : ℝ) : Y :=
  (2:ℝ) • Q (x+t • d) - (2*t-1) • fderiv ℝ Q (x+t • d) d +
    (t^2-t) • fderiv ℝ (fderiv ℝ Q) (x+t • d) d d

theorem primitive_deriv (hq : ContDiff ℝ ∞ Q) (x d : E) (t : ℝ) :
    HasDerivAt (primitive Q x d) (integrand Q (x,d) t d d d) t := by
  obtain ⟨df,h₁⟩ := contDiff_infty_iff_fderiv.mp hq
  obtain ⟨dg,h₂⟩ := contDiff_infty_iff_fderiv.mp h₁
  have dh := (contDiff_infty_iff_fderiv.mp h₂).1
  have dx : HasDerivAt (fun u : ℝ => x + u • d) d t := by
    simpa using ((hasDerivAt_id' t).smul_const d).const_add x
  have d₁ := (df _).hasFDerivAt.comp_hasDerivAt t dx
  have d₂ := ((dg _).hasFDerivAt.comp_hasDerivAt t dx).clm_apply (hasDerivAt_const t d)
  have d₃ := (((dh _).hasFDerivAt.comp_hasDerivAt t dx).clm_apply
    (hasDerivAt_const t d)).clm_apply (hasDerivAt_const t d)
  have du := ((hasDerivAt_id' t).const_mul 2).sub_const 1
  have dv := (hasDerivAt_pow 2 t).sub (hasDerivAt_id' t)
  convert ((d₁.const_smul (2:ℝ)).sub (du.smul d₂)).add (dv.smul d₃) using 1
  simp only [integrand,ContinuousLinearMap.smul_apply,Function.comp_apply,map_zero,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.add_apply]
  norm_num

theorem trapezoid [CompleteSpace Y] (hq : ContDiff ℝ ∞ Q) (x d : E) :
    (2:ℝ) • (Q (x+d) - Q x) - (fderiv ℝ Q x d + fderiv ℝ Q (x+d) d) =
      error Q (x,d) d d d := by
  have i : Continuous (integrand Q (x,d)) :=
    (integrand_cont hq).comp (continuous_const.prodMk continuous_id')
  have j := i.clm_apply (continuous_const (y := d))
  have k := j.clm_apply (continuous_const (y := d))
  have l := k.clm_apply (continuous_const (y := d))
  rw [error,ContinuousLinearMap.intervalIntegral_apply (i.intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply (j.intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply (k.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv hq x d t)
      (l.intervalIntegrable _ _)]
  norm_num [primitive]
  module

assert_kernel_only Third
assert_kernel_only secondGroup
assert_kernel_only secondSpace
assert_kernel_only thirdGroup
assert_kernel_only thirdSpace
assert_kernel_only integrand
assert_kernel_only error
assert_kernel_only integrand_cont
assert_kernel_only error_cont
assert_kernel_only error_eq
assert_kernel_only primitive
assert_kernel_only primitive_deriv
assert_kernel_only trapezoid

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
