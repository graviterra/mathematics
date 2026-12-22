import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportChord

/-!
# Two additional powers in the vertical response at every order
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {U V : X → ℝ}
  {hc : Complete F} {hg : Complete G} {h : ℝ} {j m n : ℕ} {x : X}

theorem vertical_all (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (hp : AtRest (j+4) (posMap hc h) (posMap hg h))
    (hs : Strip (j+1) (posMap hc h) (posMap hg h)) (x : X)
    (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hu : (fun s : ℝ => (hg.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hh : 0 ≤ h) (hj : 3 ≤ j)
    (hf : (fun y => F y - G y) =O[𝓝 0] fun y => ‖y‖^j) :
    (fun s : ℝ => fderiv ℝ (posMap hc h) (s • x,0) (0,F (s • x) - G (s • x)))
      =o[𝓝 0] fun s => s^(j+2) := by
  have a := ray_linear x
  have d := (hf.comp_tendsto (a.trans_tendsto tendsto_id)).trans (a.norm_left.pow _)
  have e := action_error af ag g0 hs x
  suffices v : (fun s : ℝ => (hc.atTime h (s • x,0)).2 - (hg.atTime h (s • x,0)).2)
      =o[𝓝 0] fun s => s^(j+2) from
    (v.sub e).congr_left fun s => by rw [sub_sub_cancel]; rfl
  have hd : (fun s : ℝ => F (s • x) - G (s • x)) =O[𝓝 0] fun s => s^j := d
  have hq := (posMap_analytic hc af h).contDiff (n := ∞)
  have hr := (posMap_analytic hg ag h).contDiff (n := ∞)
  have a := zero_linear (g := fun x => posMap hc h (x,0))
    (by have d := (contDiff_infty_iff_fderiv.mp hq).1; fun_prop)
    (congrArg Prod.fst (still hc af.contDiff f0 h)) x
  have b := zero_linear (g := fun x => posMap hg h (x,0))
    (by have d := (contDiff_infty_iff_fderiv.mp hr).1; fun_prop)
    (congrArg Prod.fst (still hg ag.contDiff g0 h)) x
  have k := (pure_ray hq hr hp (ray_linear x)).trans_isBigO
    (isLittleO_pow_pow (by omega : j+1 < j+4)).isBigO
  have e := apply_small ((small_adjoint (vblock_strip hq hr hs (ray_linear x))).add
    (vblock_outer hq hr hs a b k)) hu
  have delta := chord_high af ag wf wg f0 g0 hp x hv hu hh hj hf
  refine paired_gain hd (action_error af ag g0 hs x) (vblock_close hc af wf f0 hv)
    ((delta.sub e).congr_left ?_)
  intro s
  dsimp only
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_sub]
  abel

assert_kernel_only vertical_all

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
