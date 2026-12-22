import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityAction

/-! # From quantized turning integrals to the harmonic potential without an inverse regularity assumption -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V : ℝ → ℝ} {a b r E : ℝ}

theorem rigidity_of_grid (cv : Continuous V) (v0 : V 0 = 0) (ev : ∀ x, V (-x) = V x)
    (mono : StrictMonoOn V (Ici 0)) (dv : ∀ a > 0, ∃ b > 0, HasDerivAt V b a)
    {h : ℝ} (hh : 0 < h)
    (grid : ∀ a > 0, ∃ n : ℕ, 0 < n ∧
      (∫ x in (0:ℝ)..a, (√(2*(V a-V x)))⁻¹) = h/(2*n)) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : ℝ, V x = (n*π/h)^2*x^2/2 := by
  classical
  let T := fun E : ℝ => if H : ∃ a > 0, V a = E then
    (∫ x in (0:ℝ)..H.choose, (√(2*(E-V x)))⁻¹) else h/(2*1)
  apply rigidity (T := T) cv v0 ev mono _ hh
  · intro E _
    unfold T
    split
    · rename_i H
      simpa only [H.choose_spec.2] using grid H.choose H.choose_spec.1
    · exact ⟨1,by decide,by simp⟩
  · intro r hr E he
    obtain ⟨a,ha,eq⟩ := intermediate_value_Icc hr.le cv.continuousOn
      (show E ∈ Icc (V 0) (V r) by rw [v0]; exact ⟨he.1.le,he.2.le⟩)
    have H : ∃ a > 0, V a = E := by
      refine ⟨a,lt_of_le_of_ne ha.1 ?_,eq⟩
      intro e
      exact he.1.ne (by rw [← eq,← e,v0])
    have pos := H.choose_spec.1
    have lt : H.choose < r := by
      by_contra! ge
      have le := mono.monotoneOn hr.le pos.le ge
      rw [H.choose_spec.2] at le
      exact he.2.not_ge le
    obtain ⟨b,hb,hd⟩ := dv _ pos
    unfold T
    rw [dif_pos H]
    exact action_deriv cv mono pos lt H.choose_spec.2 hd hb
  · intro x hx
    obtain ⟨b,hb,d⟩ := dv x hx
    exact ⟨b,hb.ne',d⟩

assert_kernel_only rigidity_of_grid
end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
