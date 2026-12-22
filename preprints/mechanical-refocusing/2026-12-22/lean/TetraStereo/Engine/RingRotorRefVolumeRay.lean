import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeDefs
import Mathlib.Analysis.Calculus.LHopital

/-!
# The restoring quadratic form inherits the displacement bound
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}

theorem potential_blowup (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (f0 : F 0 = 0) (x : X) :
    Tendsto (fun s : ℝ => V (s • x) / s^2) (𝓝[>] 0) (𝓝 (quadratic F x)) := by
  have line (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => V (s • x)) ⟪-F (t • x),x⟫_ℝ t :=
    (hw _).comp_hasDerivAt t (line t)
  have r (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).pow 2
  apply HasDerivAt.lhopital_zero_right_on_Ico zero_lt_one (fun t _ => d t) (fun t _ => r t)
    (hw.diff.continuous.comp (continuous_id'.smul continuous_const)).continuousOn
    (by fun_prop) (fun t ht => mul_ne_zero two_ne_zero ht.1.ne') (by simpa using v0) (by simp)
  have b : HasDerivAt (fun t : ℝ => F (t • x)) (fderiv ℝ F 0 x) 0 :=
    (hf.differentiable one_ne_zero 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line 0) (by simp)
  have f := ((b.neg.inner ℝ (hasDerivAt_const (0:ℝ) x)).div_const 2)
  have e := f.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
  simp [f0] at e
  unfold quadratic
  refine e.congr' ?_
  filter_upwards with t
  simp [slope_def_field,f0,div_eq_mul_inv,mul_comm,mul_left_comm]

theorem quadratic_bound [FiniteDimensional ℝ X] (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) :
    Bound (quadratic F) τ := by
  intro x
  have hz := Period.odd_force hc hf he 0
  rw [neg_zero] at hz
  haveI : IsAddTorsionFree X := .of_isTorsionFree ℝ _
  have f0 : F 0 = 0 := neg_eq_self.mp hz.symm
  apply ge_of_tendsto (tendsto_const_nhds.mul (potential_blowup hf hw v0 f0 x))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ps : 0 < s := hs
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have e := coercive hc hf hw v0 he ht (s • x)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at e
  linarith

assert_kernel_only potential_blowup
assert_kernel_only quadratic_bound



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
