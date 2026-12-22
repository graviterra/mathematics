import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportQuarter
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Endpoint velocity from the potential slope without continuous force
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff



variable {f V q v : ℝ → ℝ} {T a h t x : ℝ}

open Real

theorem Quarter.strict (Q : Quarter f q v T a) : StrictMonoOn q (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) Q.qcont
  rw [interior_Icc]
  intro t ht
  have h : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  rw [(Q.dq _ h).deriv]
  exact Q.speed _ h

theorem Quarter.below (Q : Quarter f q v T a) (ht : t ∈ Ico 0 T) : q t < a := by
  rw [← Q.turn]
  exact Q.strict (Ico_subset_Icc_self ht) (right_mem_Icc.mpr Q.time.le) ht.2

theorem Quarter.left {g : ℝ → ℝ} (Q : Quarter f q v T a) (c : ContinuousOn g (Icc 0 T)) :
    Tendsto g (𝓝[<] T) (𝓝 (g T)) :=
  (c T (right_mem_Icc.mpr Q.time.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT Q.time) Ico_subset_Icc_self))

theorem Quarter.scale_limit (Q : Quarter f q v T a) (hw : Work f V)
    (en : ∀ t ∈ Icc 0 T, (v t)^2/2 + V (q t) = V a) :
    Tendsto (fun t => v t / √(a-q t)) (𝓝[<] T) (𝓝 (√(-2*f a))) ∧ 0 ≤ -2*f a := by
  have dx : HasDerivAt V (-f a) a := by
    have d : HasDerivAt V (1*(-f a)) a := (hw a).hasDerivAt
    rwa [one_mul] at d
  have k : Tendsto q (𝓝[<] T) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [Q.turn] using Q.left Q.qcont,?_⟩
    filter_upwards [Ico_mem_nhdsLT Q.time] with t ht
    exact (Q.below ht).ne
  have b : Tendsto (fun t => (v t / √(a-q t))^2) (𝓝[<] T) (𝓝 (-2*f a)) := by
    rw [show -2*f a = 2*(-f a) by ring]
    refine (tendsto_const_nhds.mul (dx.tendsto_slope.comp k)).congr' ?_
    filter_upwards [Ico_mem_nhdsLT Q.time] with t ht
    simp only [Function.comp_apply,slope_def_field,div_pow,sq_sqrt (sub_nonneg.mpr (Q.below ht).le)]
    rw [← neg_sub (q t) a,div_neg,← mul_div_assoc]
    have d := en t (Ico_subset_Icc_self ht)
    rw [show 2*(V (q t) - V a) = -(v t)^2 by linarith,neg_div]
  refine ⟨b.sqrt.congr' ?_,ge_of_tendsto b (Eventually.of_forall fun _ => sq_nonneg _)⟩
  filter_upwards [Ico_mem_nhdsLT Q.time] with t ht
  exact sqrt_sq (div_nonneg (Q.speed t ht).le (sqrt_nonneg _))

assert_kernel_only Quarter.strict
assert_kernel_only Quarter.below
assert_kernel_only Quarter.left
assert_kernel_only Quarter.scale_limit



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
