import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportTrilinear

/-!
# The reverse chord identity to arbitrary order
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

theorem phase_bound (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0)
    (h : ℝ) (x : X) :
    (fun s : ℝ => hc.atTime h (s • x,0)) =O[𝓝 0] fun s => s := by
  have d : Differentiable ℝ (hc.atTime h) := fun y =>
    (hc.analytic_atTime af h y (mem_univ _)).differentiableAt
  have m : DifferentiableAt ℝ (fun s : ℝ => hc.atTime h (s • x,0)) 0 := by fun_prop
  simpa [still hc af.contDiff f0] using m.isBigO_sub

theorem chord_high (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (hp : AtRest (j+4) (posMap hc h) (posMap hg h)) (x : X)
    (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hu : (fun s : ℝ => (hg.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hh : 0 ≤ h) (hj : 3 ≤ j)
    (hf : (fun y => F y - G y) =O[𝓝 0] fun y => ‖y‖^j) :
    let Q := posMap hc h
    let R := posMap hg h
    let z := fun s : ℝ => (s • x,(0:X))
    (fun s => ((VBlock Q (z s)).adjoint + VBlock Q (Q (z s),0)) (hc.atTime h (z s)).2 -
      ((VBlock R (z s)).adjoint + VBlock R (R (z s),0)) (hg.atTime h (z s)).2)
        =o[𝓝 0] fun s => s^(j+4) := by
  have hq := (posMap_analytic hc af h).contDiff (n := ∞)
  have hr := (posMap_analytic hg ag h).contDiff (n := ∞)
  have a := double_ray hq hr hp (congrArg Prod.fst (still hc af.contDiff f0 h))
    (congrArg Prod.fst (still hg ag.contDiff g0 h)) x
  by_cases l : j = 3
  · exact chord_difference af ag wf wg f0 g0 hp x hv hu (.inl l)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ j)
  have r := hc.atTime_sub_isBigO hg af.contDiff ag.contDiff f0 g0 hf hh
  have k : MatchAt (n+3) (hc.atTime h) (hg.atTime h) :=
    fun i hi => analytic_jet_eq_of_isBigO (hc.analytic_atTime af h) (hg.analytic_atTime ag h)
      r i (by omega)
  have c := ray_linear (x,(0:X))
  have d : (fun s : ℝ => hc.atTime h (s • x,0) - hg.atTime h (s • x,0))
      =O[𝓝 0] fun s => s^(n+4) := by
    simpa only [Function.comp_def,Prod.smul_mk,smul_zero] using
      (r.comp_tendsto (c.trans_tendsto tendsto_id)).trans (c.norm_left.pow _)
  have b := triple_diff hq hr (k.posMap af ag) (phase_bound hc af f0 h x)
    (phase_bound hg ag g0 h x) d hv hu
  refine ((a.const_smul_left (2:ℝ)).sub b).congr_left fun s => ?_
  dsimp only [Pi.smul_apply]
  rw [chord hc af wf h (s • x),chord hg ag wg h (s • x)]
  simp only [smul_sub,segment,rev]
  abel

assert_kernel_only phase_bound
assert_kernel_only chord_high

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
