import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportScale

/-!
# Normalized recurrence for all nonempty subsets
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {n : ℕ} {w : Fin n → ℝ} {a : ∀ i, Clock.Wave (w i)}
    {I : Finset (Fin n)} {h t : ℝ}

theorem Tests.undo (p : Tests a h) (i : Fin n) (I : Finset (Fin n)) :
    integralMode w a h I = integralMode w a h ∅ * scale a h I * (1 + residual a h I) := by
  rw [residual,add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero (p.empty_ne i) (p.scale_ne I))]

theorem Tests.down (p : Tests a h) (i : Fin n) (hi : i ∈ I) :
    integralMode w a h (I.erase i) =
      scale a h I * (1-z a h i) * (1 + residual a h (I.erase i)) := by
  have m : ratio a h i * scale a h (I.erase i) = scale a h I := Finset.mul_prod_erase _ _ hi
  rw [p.undo i,(p.common i).1,p.z_eq i,← m,ratio]
  have e := p.cos_ne i
  field_simp

theorem Tests.up (p : Tests a h) (i : Fin n) (hi : i ∈ Iᶜ) :
    w i * integralMode w a h (insert i I) =
      -(scale a h I * z a h i * (1 + residual a h (insert i I))) := by
  have m : scale a h (insert i I) = ratio a h i * scale a h I :=
    Finset.prod_insert (Finset.mem_compl.mp hi)
  rw [p.undo i,(p.common i).1,m,z,ratio]
  have e := p.cos_ne i
  field_simp

theorem Tests.normalized (p : Tests a h) (I : Finset (Fin n)) (hi : I.Nonempty) :
    (∑ i ∈ I, (1-z a h i)*residual a h (I.erase i)) -
      (∑ i ∈ Iᶜ, z a h i * residual a h (insert i I)) = 1 - (I.card:ℝ) := by
  have k := recurrence a h I
  rw [initial_zero a hi,sub_zero,p.endpoint,p.total] at k
  have d := Finset.sum_congr rfl (fun i h' => p.down i (I := I) h')
  have u := Finset.sum_congr rfl (fun i h' => p.up i (I := I) h')
  rw [d,u,Finset.sum_neg_distrib,← Finset.sum_add_sum_compl I (z a h)] at k
  simp only [mul_add,mul_one,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at k
  apply mul_left_cancel₀ (p.scale_ne I)
  linear_combination k

assert_kernel_only Tests.undo
assert_kernel_only Tests.down
assert_kernel_only Tests.up
assert_kernel_only Tests.normalized

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
