import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeSpan

/-!
# Global solvability of the variational equation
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


theorem variation_agree (ha : Continuous A) {f g : ℝ → Y} {t : ℝ}
    (hf : ∀ s ∈ Icc (-|t|) |t|, HasDerivAt f (A s (f s)) s)
    (hg : ∀ s ∈ Icc (-|t|) |t|, HasDerivAt g (A s (g s)) s)
    (h : f 0 = g 0) : f t = g t := by
  by_cases ht : t = 0
  · exact ht ▸ h
  have pt := abs_pos.mpr ht
  obtain ⟨K,hk⟩ := operator_bound ha |t|
  exact ODE_solution_unique_of_mem_Icc (v := fun s => A s) (s := fun _ => univ) (K := K)
    (fun s hs => (operator_lipschitz (hk s (Ioo_subset_Icc_self hs))).lipschitzOnWith)
    ⟨neg_lt_zero.mpr pt,pt⟩
    (HasDerivAt.continuousOn hf) (fun s hs => hf s (Ioo_subset_Icc_self hs)) (fun _ _ => trivial)
    (HasDerivAt.continuousOn hg) (fun s hs => hg s (Ioo_subset_Icc_self hs)) (fun _ _ => trivial)
    h ⟨neg_abs_le t,le_abs_self t⟩

theorem variation [FiniteDimensional ℝ Y] (ha : Continuous A) (y : Y) :
    ∃ w : ℝ → Y, w 0 = y ∧ ∀ t, HasDerivAt w (A t (w t)) t := by
  choose g ini dg using fun t : ℝ => variation_span ha y
    (show 0 < |t| + 1 by positivity)
  let f := fun t => g t t
  refine ⟨f,ini 0,fun t => ?_⟩
  have hnear : f =ᶠ[𝓝 t] g t := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (lt_add_one |t|))] with r hr
    apply variation_agree ha _ _ ((ini r).trans (ini t).symm)
    · intro s h
      exact dg r s ⟨by linarith only [h.1], by linarith only [h.2]⟩
    · intro s h
      exact dg t s ⟨by linarith only [h.1,hr],by linarith only [h.2,hr]⟩
  exact (dg t t ⟨by linarith only [neg_abs_le t],by linarith only [le_abs_self t]⟩
    ).congr_of_eventuallyEq hnear

assert_kernel_only variation_agree
assert_kernel_only variation

end TetraStereo.Engine.RingSaddle.Passage
end
