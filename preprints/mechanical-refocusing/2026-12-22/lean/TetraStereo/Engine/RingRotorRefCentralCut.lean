import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralPatch
import TetraStereo.Engine.RingRotorIslandTransfer

/-!
# Smooth comparison dynamics inside a small ball

The replacement potential is constant near the singularity and unchanged
outside the chosen radius. No trajectory used in identification will reach
the modified region.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set Filter Metric
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U Q : X → ℝ} {F H : X → X} {x : X} {a c : ℝ}

def cut (U : X → ℝ) (c a : ℝ) (x : X) :=
  c + Real.smoothTransition ((2 * ‖x‖ - a) / a) * (U x - c)

omit [InnerProductSpace ℝ X] in
theorem cut_out (ha : 0 < a) (hx : a ≤ ‖x‖) : cut U c a x = U x := by
  have h : 1 ≤ (2 * ‖x‖ - a) / a := (one_le_div ha).mpr (by linarith only [hx])
  rw [cut,Real.smoothTransition.one_of_one_le h,one_mul,add_sub_cancel]

omit [InnerProductSpace ℝ X] in
theorem cut_zero (ha : 0 < a) (hx : ‖x‖ ≤ a/2) : cut U c a x = c := by
  have h : (2 * ‖x‖ - a) / a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) ha.le
  rw [cut,Real.smoothTransition.zero_of_nonpos h,zero_mul,add_zero]

theorem cut_smooth (hu : ∀ x ≠ 0, ContDiffAt ℝ 2 U x) (ha : 0 < a) (c : ℝ) :
    ContDiff ℝ 2 (cut U c a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖(0 : X)‖ < a/2 by rw [norm_zero]; positivity))] with y hy
    exact cut_zero ha hy.le
  have hn : ContDiffAt ℝ 2 (fun y => (2 * ‖y‖ - a) / a) x :=
    ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).sub contDiffAt_const).div_const a
  exact contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp x hn).mul
    ((hu x hx).sub contDiffAt_const))

theorem WorkOn.same (hu : WorkOn puncture F U) (hh : Work H (cut U c a))
    (ha : 0 < a) (hx : a < ‖x‖) : H x = F x := by
  have he : U =ᶠ[𝓝 x] cut U c a := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact (cut_out ha hy.le).symm
  have hu' := hu x (norm_pos_iff.mp (ha.trans hx))
  have hi := ((hh x).congr_of_eventuallyEq he).unique hu'
  exact neg_injective (ext_inner_right ℝ fun y => DFunLike.congr_fun hi y)

variable [FiniteDimensional ℝ X]

theorem cut_model (hu : ∀ x ≠ 0, ContDiffAt ℝ 2 U x) (ha : 0 < a) (c : ℝ) :
    ∃ H, Work H (cut U c a) ∧ ContDiff ℝ 1 H := by
  have h := cut_smooth hu ha c
  exact ⟨_,accel_work (h.differentiable (by norm_num)),accel_reg h⟩

/-- A bounded force outside one ball suffices once the singular core
has been replaced. The bound on the core is allowed to depend on the cut. -/
theorem bound_of_tail (hd : ContDiff ℝ 1 H) {R K : ℝ}
    (hb : ∀ x, R < ‖x‖ → ‖H x‖ ≤ K) : ∃ L : ℝ, ∀ x, ‖H x‖ ≤ L := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:X) R).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine ⟨max B K,?_⟩
  intro x
  rcases le_or_gt ‖x‖ R with hx | hx
  · exact (hB _ (by simpa using hx)).trans (le_max_left _ _)
  · exact (hb _ hx).trans (le_max_right _ _)

assert_kernel_only cut_out
assert_kernel_only cut_zero
assert_kernel_only cut_smooth
assert_kernel_only WorkOn.same
assert_kernel_only cut_model
assert_kernel_only bound_of_tail

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
