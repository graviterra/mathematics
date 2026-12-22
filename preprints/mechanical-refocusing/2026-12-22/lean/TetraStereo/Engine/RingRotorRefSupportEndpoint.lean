import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportTurn

/-!
# Both left derivatives at a turning point, including a flat turn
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

theorem Quarter.derivatives (Q : Quarter f q v T a) (hw : Work f V)
    (en : ∀ t ∈ Icc 0 T, (v t)^2/2 + V (q t) = V a) :
    HasDerivWithinAt q (v T) (Iic T) T ∧ HasDerivWithinAt v (f (q T)) (Iic T) T := by
  have s := Ico_mem_nhdsLT Q.time
  have dy : HasDerivWithinAt q (v T) (Iic T) T := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (Q.dq t ht).differentiableAt.differentiableWithinAt)
      ((Q.qcont T (right_mem_Icc.mpr Q.time.le)).mono Ico_subset_Icc_self) s
      ((Q.left Q.vcont).congr' ?_)
    filter_upwards [s] with t ht using (Q.dq t ht).deriv.symm
  let u := fun t => √(a-q t)
  have du (t) (ht : t ∈ Ico 0 T) : HasDerivAt u (-v t / (2 * u t)) t :=
    ((Q.dq _ ht).const_sub a).sqrt (sub_pos.mpr (Q.below ht)).ne'
  have cu : ContinuousOn u (Icc 0 T) := (continuousOn_const.sub Q.qcont).sqrt
  obtain ⟨b,nn⟩ := Q.scale_limit hw en
  have ux : HasDerivWithinAt u (-(√(-2*f a))/2) (Iic T) T := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun t ht => (du t ht).differentiableAt.differentiableWithinAt)
      ((cu T (right_mem_Icc.mpr Q.time.le)).mono Ico_subset_Icc_self) s
      ((b.neg.div_const 2).congr' ?_)
    filter_upwards [s] with t ht
    rw [(du t ht).deriv]
    simp only [u,div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨dy,HasDerivWithinAt.Iic_of_Iio ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio,Q.turn]
  have l := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp ux.Iio_of_Iic
  have p := b.mul l
  rw [show √(-2*f a) * (-(√(-2*f a))/2) = f a by nlinarith [sq_sqrt nn]] at p
  refine p.congr' ?_
  filter_upwards [s] with t ht
  have ne : u t ≠ 0 := (sqrt_pos.mpr (sub_pos.mpr (Q.below ht))).ne'
  have e : u T = 0 := by simp [u,Q.turn]
  change v t / u t * slope u T t = slope v T t
  rw [slope_def_field,slope_def_field,e,Q.rest,sub_zero,sub_zero,← mul_div_assoc,
    div_mul_cancel₀ _ ne]

assert_kernel_only Quarter.derivatives



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
