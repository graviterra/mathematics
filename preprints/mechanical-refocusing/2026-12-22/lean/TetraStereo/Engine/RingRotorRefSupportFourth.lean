import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockFifth
import TetraStereo.Engine.RingRotorRefFourierLeading
import TetraStereo.Engine.RingRotorRefSupportCubic

/-!
# The fifth order duration test cannot be replaced by fourth order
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

open Real

theorem after_turns (c : Cubic F P A T N) (hc : Complete F)
    (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (odd : ∀ x, F (-x) = -F x) (hz : P 1 = -1) (Z : Submodule ℝ ℝ) :
    MatchAt 4 (restMap Z hc (4*π)) (restMap Z hc (2*π)) := by
  have j := full_turn c hc af hw odd hz sin_two_pi cos_two_pi
  have e : 4*π = 2*π+2*π := by ring
  have k := full_turn c hc af hw odd hz (t := 4*π)
    (by rw [e,sin_add_two_pi,sin_two_pi]) (by rw [e,cos_add_two_pi,cos_two_pi])
  let q := fun t x => posMap hc t (x,(0:ℝ))
  have a (t : ℝ) : AnalyticOnNhd ℝ (q t) univ := fun x _ =>
    (posMap_analytic hc af t (x,0) (mem_univ _)).comp (f := fun y => (y,0)) (x := x)
      (analyticAt_id.prod analyticAt_const)
  have b : (fun x => q (4*π) x - q (2*π) x) =O[𝓝 0] fun x => ‖x‖^5 :=
    (k.sub j).congr_left fun x => by rw [sub_sub_sub_cancel_right]
  intro i hi
  change iteratedFDeriv ℝ i (q (4*π) ∘ Z.subtypeL) 0 =
    iteratedFDeriv ℝ i (q (2*π) ∘ Z.subtypeL) 0
  have z (t : ℝ) := (a t).contDiff (n := ∞)
  rw [Z.subtypeL.iteratedFDeriv_comp_right (z _) 0 (i := i) (by exact mod_cast le_top),
    Z.subtypeL.iteratedFDeriv_comp_right (z _) 0 (i := i) (by exact mod_cast le_top),
    map_zero,analytic_jet_eq_of_isBigO (a _) (a _) b i (by omega)]

def spring : Unit → Bond ℝ ℝ := fun _ =>
  ⟨ContinuousLinearMap.id ℝ ℝ,1,1,1,one_pos,one_pos,one_pos⟩

def background : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)

theorem symmetric : background.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪background x,y⟫_ℝ = ⟪x,background y⟫_ℝ
  simp [background]

theorem active : detector Finset.univ spring 1 ≠ 0 := by
  intro e
  exact one_ne_zero ((detector_iff _ _).mp e () (Finset.mem_univ _))

theorem fourth {L : Set ℝ} {h : ℝ} (hl : h ∈ L) (hn : h ≠ 0) :
    let r := mixed_split Finset.univ spring background symmetric
    let Z := (quiet (background + detector Finset.univ spring) (detector Finset.univ spring) L)ᗮ
    MatchAt 4 (restMap Z r.complete (4*π)) (restMap Z r.complete (2*π)) ∧
      ¬ MatchAt 5 (restMap Z r.complete (4*π)) (restMap Z r.complete (2*π)) := by
  intro r Z
  have a := mixed_analytic Finset.univ spring background
  have c := mixed_cubic Finset.univ spring background
  have hz : nearMatrix Finset.univ spring background 1 = -1 := by
    simp [nearMatrix,spring,background,Bond.near,Bond.linear]
  refine ⟨after_turns c r.complete a r.work (mixed_odd _ _ _) hz Z,?_⟩
  rw [fifth_iff c r a hl hn ⟨1,active⟩ (by positivity) (by positivity)]
  linarith [pi_pos]

assert_kernel_only after_turns
assert_kernel_only spring
assert_kernel_only background
assert_kernel_only symmetric
assert_kernel_only active
assert_kernel_only fourth

end Sharp

end TetraStereo.Engine.RingSaddle.Passage.Clock
end
