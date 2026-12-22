import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorIslandBound

/-!
# A bounded level of a first integral suffices for continuation
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Metric
open scoped NNReal
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {B R : ℝ} {A : ℝ → Y →L[ℝ] Y}


/-- Cut off the speed only, retaining the direction. The integral is
preserved even in the modified equation. The modification is therefore
inactive on the whole orbit through the specified point. -/
theorem integral_flow [FiniteDimensional ℝ Y] {H : Y → Y} {J : Y → ℝ}
    (hl : LocallyLipschitz H) (y : Y)
    (hJ : ∀ z, ∃ D : Y →L[ℝ] ℝ, HasFDerivAt J D z ∧ D (H z) = 0)
    (hb : ∀ z, J z = J y → ‖z‖ ≤ B) :
    ∃ w : ℝ → Y, w 0 = y ∧ ∀ t, HasDerivAt w (H (w t)) t := by
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : Y) (B+1)).exists_bound_of_continuousOn
    hl.continuous.continuousOn
  have h (x : Y) : ‖taper B x • H x‖ ≤ max M 0 := by
    rcases le_total ‖x‖ (B+1) with hx | hx
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (taper_le B x)).trans
        ((hm _ (by simpa using hx)).trans (le_max_left _ _))
    · rw [taper_off hx,zero_smul,norm_zero]; exact le_max_right _ _
  obtain ⟨w,wi,dw⟩ := bounded_flow (taper_mul B hl) h y
  have dj (t : ℝ) : HasDerivAt (fun s => J (w s)) 0 t := by
    obtain ⟨D,dj,hz⟩ := hJ (w t)
    simpa [hz] using dj.comp_hasDerivAt t (dw t)
  refine ⟨w,wi,fun t => ?_⟩
  have ht : J (w t) = J (w 0) := is_const_of_deriv_eq_zero
    (fun r => (dj r).differentiableAt) (fun r => (dj r).deriv) t 0
  rw [wi] at ht
  simpa only [taper_eq (hb _ ht),one_smul] using dw t

assert_kernel_only integral_flow

end TetraStereo.Engine.RingSaddle.Passage
end
