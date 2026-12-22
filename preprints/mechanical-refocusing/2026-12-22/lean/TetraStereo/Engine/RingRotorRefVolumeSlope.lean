import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeVirial

/-!
# A smooth slope from global supporting lines
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff





theorem supported_derivative {f : ℝ → ℝ} {m x : ℝ}
    (h : ∀ x y : ℝ, 0 < x → f x + (y-x)*(m*f x/x) ≤ f y) (hx : 0 < x) :
    HasDerivAt f (m*f x/x) x := by
  let d := fun y => y + m*(x-y)
  have cd : Continuous d := by unfold d; fun_prop
  have dx : d x = x := by simp [d]
  let a := m*f x/x
  let g := fun y => m*f x / d y
  have cl : Tendsto g (𝓝[≠] x) (𝓝 a) := by
    have c : ContinuousAt g x := continuousAt_const.div cd.continuousAt (by rw [dx]; exact hx.ne')
    simpa only [g,dx,a] using (c.continuousWithinAt (s := {x}ᶜ)).tendsto
  have p : ∀ᶠ y in 𝓝[≠] x, min a (g y) ≤ slope f x y ∧ slope f x y ≤ max a (g y) := by
    have hd : 0 < d x := by rw [dx]; exact hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx),
      mem_nhdsWithin_of_mem_nhds (cd.continuousAt.eventually (lt_mem_nhds hd))] with y ne hy dy
    have lo : (y-x)*a ≤ f y - f x := by unfold a; linarith only [h x y hx]
    have hi : f y - f x ≤ (y-x)*g y := by
      have t := h y x hy
      have k := mul_le_mul_of_nonneg_right t hy.le
      rw [add_mul,mul_assoc (x-y),div_mul_cancel₀ _ hy.ne'] at k
      unfold g
      rw [← mul_div_assoc,le_div_iff₀ dy]
      unfold d
      linarith only [k]
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ x from ne) with l|l
    · exact ⟨le_trans (min_le_right _ _) ((le_div_iff_of_neg (sub_neg.mpr l)).mpr
        (by rw [mul_comm]; exact hi)),le_trans ((div_le_iff_of_neg (sub_neg.mpr l)).mpr
        (by rw [mul_comm]; exact lo)) (le_max_left _ _)⟩
    exact ⟨le_trans (min_le_left _ _) ((le_div_iff₀ (sub_pos.mpr l)).mpr
      (by rw [mul_comm]; exact lo)),le_trans ((div_le_iff₀ (sub_pos.mpr l)).mpr
      (by rw [mul_comm]; exact hi)) (le_max_right _ _)⟩
  have ct : Tendsto (fun _ : ℝ => a) (𝓝[≠] x) (𝓝 a) := tendsto_const_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ct.min cl : Tendsto (fun y => min a (g y)) _ _)
    (by simpa using ct.max cl : Tendsto (fun y => max a (g y)) _ _)
    (p.mono fun _ h => h.1) (p.mono fun _ h => h.2)

assert_kernel_only supported_derivative



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
