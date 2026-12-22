import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorShearBound
import TetraStereo.Engine.RingRotorIslandFlow
import TetraStereo.Engine.RingRotorVolumeVariation

/-!
# Complete equations for forces with at most linear growth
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


variable [FiniteDimensional ℝ Y] {H : Y → Y} {K : ℝ≥0}

theorem linear_span (hl : LocallyLipschitz H) (hk : ∀ z, ‖H z‖ ≤ K * max ‖z‖ 1)
    (y : Y) :
    ∃ f : ℝ → Y, f 0 = y ∧
      ∀ t ∈ Ioo (-R) R, HasDerivAt f (H (f t)) t := by
  let B := max ‖y‖ 1 * Real.exp (K * R)
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : Y) (B+1)).exists_bound_of_continuousOn
    hl.continuous.continuousOn
  have h (x : Y) : ‖taper B x • H x‖ ≤ max M 0 := by
    rcases le_total ‖x‖ (B+1) with hx | hx
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (taper_le B x)).trans
        ((hm _ (by simpa using hx)).trans (le_max_left _ _))
    · rw [taper_off hx,zero_smul,norm_zero]; exact le_max_right _ _
  obtain ⟨f,hi,df⟩ := bounded_flow (taper_mul B hl) h y
  refine ⟨f,hi,fun t ht => ?_⟩
  let g := fun s => (f s,(1:ℝ))
  let w := fun s => (taper B (f s) • H (f s),(0:ℝ))
  have hw (s : ℝ) : ‖w s‖ ≤ K * ‖g s‖ := by
    simp only [w,g,Prod.norm_def,norm_zero,norm_one]
    rw [max_eq_left (norm_nonneg _),norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg (H (f s))) (taper_le B (f s))).trans (hk _)
  have hh := growth_both (K := K) (f := g) (w := w) ht
    (fun s _ => (df s).prodMk (hasDerivAt_const s (1:ℝ))) (fun s _ => hw s)
  simp only [g,Prod.norm_def,hi,norm_one] at hh
  simpa only [taper_eq (show ‖f t‖ ≤ B from (le_max_left _ _).trans hh),one_smul] using df t

theorem linear_flow (hl : LocallyLipschitz H) (hk : ∀ z, ‖H z‖ ≤ K * max ‖z‖ 1)
    (y : Y) : ∃ w : ℝ → Y, w 0 = y ∧ ∀ t, HasDerivAt w (H (w t)) t := by
  choose g ini dg using fun t : ℝ => linear_span (R := |t|+1) hl hk y
  let f := fun t => g t t
  refine ⟨f,ini 0,fun t => ?_⟩
  have hnear : f =ᶠ[𝓝 t] g t := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (lt_add_one |t|))] with r hr
    apply bounded_agree hl _ _ ((ini r).trans (ini t).symm)
    · intro s h
      exact dg r s ⟨by linarith only [h.1], by linarith only [h.2]⟩
    · intro s h
      exact dg t s ⟨by linarith only [h.1,hr],by linarith only [h.2,hr]⟩
  exact (dg t t ⟨by linarith only [neg_abs_le t],by linarith only [le_abs_self t]⟩
    ).congr_of_eventuallyEq hnear

assert_kernel_only linear_span
assert_kernel_only linear_flow

end TetraStereo.Engine.RingSaddle.Passage
end
