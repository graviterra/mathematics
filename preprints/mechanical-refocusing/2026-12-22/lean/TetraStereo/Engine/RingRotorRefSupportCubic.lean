import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockFifth
import TetraStereo.Engine.RingRotorRefFourierLeading
import TetraStereo.Engine.RingRotorRefSmoothFlow

/-!
# A cancelling cubic term in an odd scalar oscillator
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Clock

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Sharp

variable {F U : ℝ → ℝ} {P A T : ℝ →L[ℝ] ℝ} {N : ℝ → ℝ → ℝ} {t s : ℝ}

open Fourier Real

theorem odd_fifth (ha : AnalyticOnNhd ℝ F univ) (odd : ∀ x, F (-x) = -F x)
    (c : Continuous U) (z : U 0 = 0) (eq : ∀ x, F x = x^3 * U x) :
    F =O[𝓝 0] fun x => ‖x‖^5 := by
  have b : F =O[𝓝 0] fun x => ‖x‖^3 := by
    have k := (isBigO_refl (fun x : ℝ => x^3) (𝓝 0)).mul ((c.tendsto 0).isBigO_one (F := ℝ))
    refine IsBigO.of_norm_left ?_
    simpa only [eq,mul_one,norm_pow] using k.norm_left.norm_right
  obtain ⟨D,d⟩ := leading ha b
  have e : D 1 = 0 := by
    refine tendsto_nhds_unique (d.ray 1) ?_
    have a := (c.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    rw [z] at a
    refine a.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have ne : x ≠ 0 := hx
    simp [eq,ne]
  have hD (x : ℝ) : D x = 0 := by simpa [e] using d.hom x 1
  obtain ⟨B,f⟩ := leading (n := 4) ha (by simpa only [hD,sub_zero] using d.err)
  have hB (x : ℝ) : B x = 0 := by
    have neg : B (-x) = -B x := by
      apply tendsto_nhds_unique (f.ray (-x))
      simpa only [smul_neg,odd,neg_smul,smul_neg] using (f.ray x).neg
    have q := f.hom (-1) x
    norm_num [neg] at q
    linarith
  simpa only [hB,sub_zero] using f.err

def circular : Wave (-1) where
  S := sin
  C := cos
  S0 := sin_zero
  C0 := cos_zero
  motion := ⟨hasDerivAt_sin,fun t => by simpa using hasDerivAt_cos t⟩

theorem full_turn (c : Cubic F P A T N) (hc : Complete F)
    (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (odd : ∀ x, F (-x) = -F x) (hz : P 1 = -1) (hs : sin t = 0) (hC : cos t = 1) :
    (fun x => posMap hc t (x,0) - x) =O[𝓝 0] fun x => ‖x‖^5 := by
  have d : P 1 = (-1:ℝ) • (1:ℝ) := by simpa
  refine odd_fifth ?_ ?_ (drift_cont c hc af 1 circular t) ?_ ?_
  · intro x _
    exact ((posMap_analytic hc af t (x,0) (mem_univ _)).comp (f := fun y => (y,0)) (x := x)
      (analyticAt_id.prod analyticAt_const)).sub analyticAt_id
  · intro x
    have a := congrArg Prod.fst (hc.atTime_odd af.contDiff odd t (x,0))
    rw [show -(x,(0:ℝ)) = (-x,0) by ext <;> simp,Prod.fst_neg] at a
    rw [posMap,posMap,a]
    abel
  · rw [drift_zero c hc af circular d]
    simp [circular,hs]
  intro x
  have e := position_exact c hc af hw circular d t x
  simp [show circular.C t = 1 from hC] at e
  exact sub_eq_iff_eq_add'.mpr e

assert_kernel_only odd_fifth
assert_kernel_only circular
assert_kernel_only full_turn

end Sharp

end TetraStereo.Engine.RingSaddle.Passage.Clock
end
