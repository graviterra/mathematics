import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityRemainder

/-! # The auxiliary model keeps the linearization and exposes exactly the top moment -/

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

variable {j k : ℕ} {x z : X} {M : Fin n → ι → ℝ}

theorem derivative (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (n : ℕ)
    (M : Fin n → ι → ℝ) : fderiv ℝ (aux P J n M) 0 = P := by
  have dg : ContDiff ℝ ω (aux P J n M) := fixed_parameter (aux_smooth P J n) M
  ext x
  have hx : HasDerivAt (fun s : ℝ => s • x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have du : HasDerivAt (fun s : ℝ => ∑ k, term J k.val (M k) (s • x)) 0 0 := by
    have d : ∀ k : Fin n, HasDerivAt (fun s : ℝ => term J k.val (M k) (s • x)) 0 0 := by
      intro k
      simp only [term_smul]
      simpa [zero_pow (by omega : 2*(k.val+1) ≠ 0)] using
        (hasDerivAt_pow (2*(k.val+1)+1) (0:ℝ)).smul_const (term J k.val (M k) x)
    simpa using (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => d k)
  have dl := (P.hasFDerivAt.comp_hasDerivAt 0 hx).add
    ((((clip_smooth n).differentiable (by simp) ((0:ℝ) • x : X)).hasFDerivAt.comp_hasDerivAt 0 hx).smul du)
  have dm := (dg.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by simp)
  have e := dm.unique dl
  simpa [term] using e

theorem top_entry (he : Valid J I e) (H : X →L[ℝ] X) (j : ℕ) (x z : X) :
    ⟪z,fderiv ℝ (defect J I e H j 0) x z⟫_ℝ =
    ∑ i, coeff j * mom I e i j * entry j (J i) x z := by
  have dx : HasDerivAt (fun t : ℝ => x+t • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have d := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (((Position.scaled_differentiable (smooth_defect J I e H j) 0
       (x+(0:ℝ) • z)).hasFDerivAt).comp_hasDerivAt 0 dx)
  simp only [Function.comp_def,innerSL_apply_apply,zero_smul,add_zero,top he,term,inner_sum,
    real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right] at d
  apply d.unique
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    entry_deriv j (J i) x z (coeff j * mom I e i j))

assert_kernel_only derivative
assert_kernel_only top_entry
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
