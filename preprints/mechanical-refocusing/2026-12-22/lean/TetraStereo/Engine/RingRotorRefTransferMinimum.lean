import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransferSharp
import TetraStereo.Engine.RingRotorRefGermResult
import Mathlib.Data.Set.Card

/-!
# Two different absolute durations are necessary and sufficient for an example

Counting signed sampling times can double-count a single experiment.
The lower bound counts absolute durations, including zero if sampled.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Real Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {x : X} {A T : X →L[ℝ] X}

theorem travel_abs_image (F : X → X) (L : Set ℝ) :
    travel F (abs '' L) = travel F L := by
  funext x y
  ext k
  constructor
  · rintro ⟨q,v,_,m,⟨t,ht,rfl⟩,hx,hy,hk⟩
    rw [← travel_abs_insert F ht]
    exact ⟨q,v,|t|,m,mem_insert _ _,hx,hy,hk⟩
  · rintro ⟨q,v,t,m,ht,hx,hy,hk⟩
    rcases le_total 0 t with hp|hn
    · exact ⟨q,v,|t|,m,mem_image_of_mem _ ht,hx,by rwa [abs_of_nonneg hp],hk⟩
    · refine ⟨_,_,|t|,m.reverse 0,mem_image_of_mem _ ht,by simpa,?_,?_⟩
      · simpa [abs_of_nonpos hn]
      · simpa [kinetic] using hk

/-- No common schedule with at most one absolute duration can have the
same stationary germ and distinct full observations under these hypotheses. -/
theorem Refocus.Split.two_durations [FiniteDimensional ℝ X] (r : Split F U A T)
    (hg : Complete G) (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hv : Work G V) (hf : F x = 0) (he : SameGerm F G L L x)
    (hn : observation F L ≠ observation G L) : 1 < (abs '' L).encard := by
  by_contra! h
  have hs := Set.encard_le_one_iff_subsingleton.mp h
  have he' : SameGerm F G (abs '' L) (abs '' L) x := by
    simpa only [SameGerm,observation,travel_abs_image] using he
  have eq : observation F (abs '' L) = observation G (abs '' L) := by
    apply (r.phase_iff hg ag.contDiff hv).mpr
    intro t ht
    rw [hs.eq_singleton_of_mem ht] at he'
    exact (r.single_germ hg af ag hv hf).mp he'
  exact hn (by simpa only [observation,travel_abs_image] using eq)

namespace Refocus.Shifted

theorem minimum :
    (abs '' times).encard = 2 ∧ SameGerm reference rival times times 0 ∧
    observation reference times ≠ observation rival times := by
  have pos : 0 < 2*π := by positivity
  have eq : abs '' times = times := by
    rw [times,Set.image_pair,abs_of_pos pi_pos,abs_of_pos pos]
  refine ⟨by rw [eq]; exact Set.encard_pair (by linarith [pi_pos]),
    (same_germ_iff 0).mpr zero_ne_one,fun he => ?_⟩
  exact zero_budget.2.2.1 (he.symm ▸ zero_budget.2.2.2)

/-- Separating the two times distinguishes the models already at the germ. -/
theorem separate :
    ¬ SameGerm reference rival {π} {π} 0 ∧
    SameGerm reference rival {2*π} {2*π} 0 := by
  have one (h : ℝ) := reference_split.single_germ (h := h) rival_complete
    reference_analytic rival_analytic rival_work (map_zero reference)
  rw [one,one]
  constructor
  · intro he
    have h := congrFun he (0,0)
    rw [reference_samples (by simp [times]),rival_pi] at h
    norm_num at h
  · funext ⟨x,u⟩
    rw [reference_samples (by simp [times]),rival_two_pi]

assert_kernel_only minimum
assert_kernel_only separate

end Refocus.Shifted

assert_kernel_only travel_abs_image
assert_kernel_only Refocus.Split.two_durations

end TetraStereo.Engine.RingSaddle.Passage
end
