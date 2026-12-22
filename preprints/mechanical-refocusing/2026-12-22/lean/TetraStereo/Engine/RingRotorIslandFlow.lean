import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeClip

/-!
# Bounded, locally Lipschitz fields admit entire solutions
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


variable [FiniteDimensional ℝ Y] {H : Y → Y}

theorem bounded_span (hl : LocallyLipschitz H) (hb : ∀ x, ‖H x‖ ≤ B)
    (y : Y) (hr : 0 < R) :
    ∃ f : ℝ → Y, f 0 = y ∧
      ∀ t ∈ Ioo (-R) R, HasDerivAt f (H (f t)) t := by
  let L : ℝ≥0 := ⟨B,(norm_nonneg _).trans (hb y)⟩
  let a : ℝ≥0 := ⟨R * L, by positivity⟩
  obtain ⟨K,hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall y (a : ℝ)) hl.locallyLipschitzOn
  let t₀ : Icc (-R) R := ⟨0,neg_nonpos.mpr hr.le,hr.le⟩
  have picard : IsPicardLindelof (fun _ => H) t₀ y a 0 L K :=
    IsPicardLindelof.of_time_independent (fun x _ => hb x) hk (by simp [t₀,a,mul_comm])
  obtain ⟨f,init,der⟩ := picard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f,init, fun _ hs => (der _ (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

omit [FiniteDimensional ℝ Y] in
theorem bounded_agree {f g : ℝ → Y} {t : ℝ} (hs : LocallyLipschitz H)
    (hf : ∀ s ∈ Icc (-|t|) |t|, HasDerivAt f (H (f s)) s)
    (hg : ∀ s ∈ Icc (-|t|) |t|, HasDerivAt g (H (g s)) s)
    (h : f 0 = g 0) : f t = g t := by
  by_cases ht : t = 0
  · exact ht ▸ h
  have pt := abs_pos.mpr ht
  have cf := HasDerivAt.continuousOn hf
  have cg := HasDerivAt.continuousOn hg
  obtain ⟨K,hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg))
    hs.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => H)
    (s := fun _ => f '' Icc (-|t|) |t| ∪ g '' Icc (-|t|) |t|)
    (fun _ _ => hl) ⟨neg_lt_zero.mpr pt,pt⟩
    cf (fun s h => hf s (Ioo_subset_Icc_self h))
    (fun s h => Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self h)))
    cg (fun s h => hg s (Ioo_subset_Icc_self h))
    (fun s h => Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self h)))
    h ⟨neg_abs_le t,le_abs_self t⟩

theorem bounded_flow (hl : LocallyLipschitz H) (hb : ∀ x, ‖H x‖ ≤ B) (y : Y) :
    ∃ w : ℝ → Y, w 0 = y ∧ ∀ t, HasDerivAt w (H (w t)) t := by
  choose g ini dg using fun t : ℝ => bounded_span hl hb y
    (show 0 < |t| + 1 by positivity)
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

assert_kernel_only bounded_span
assert_kernel_only bounded_agree
assert_kernel_only bounded_flow

end TetraStereo.Engine.RingSaddle.Passage
end
