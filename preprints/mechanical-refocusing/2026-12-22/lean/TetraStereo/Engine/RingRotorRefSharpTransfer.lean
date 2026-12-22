import TetraStereo.Engine.RingRotorRefSharpGronwall

/-!
# Opposite leading discrepancies cancel under propagation

No exact conjugation of the two nonlinear systems is required. A common
linearization and an antisymmetric first discrepancy suffice.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Filter Asymptotics
open scoped Topology
open scoped Filter

namespace Sharp

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H K : X → X} {P : X →L[ℝ] X} {n : ℕ} {h : ℝ}

/-- First-order superposition for discrepancies of order n+1 with
a shared cubic error from the same linearization. -/
theorem paired_flow (cf : Complete F) (cg : Complete G) (ch : Complete H) (ck : Complete K)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (ah : AnalyticOnNhd ℝ H univ) (ak : AnalyticOnNhd ℝ K univ)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (h0 : H 0 = 0) (k0 : K 0 = 0)
    (fp : (fun x => F x - P x) =O[𝓝 0] fun x => ‖x‖^3)
    (gp : (fun x => G x - P x) =O[𝓝 0] fun x => ‖x‖^3)
    (hp : (fun x => H x - P x) =O[𝓝 0] fun x => ‖x‖^3)
    (kp : (fun x => K x - P x) =O[𝓝 0] fun x => ‖x‖^3)
    (fg : (fun x => F x - G x) =O[𝓝 0] fun x => ‖x‖^(n+1))
    (hk : (fun x => H x - K x) =O[𝓝 0] fun x => ‖x‖^(n+1))
    (bal : (fun x => (F x - G x) + (H x - K x)) =O[𝓝 0] fun x => ‖x‖^(n+3))
    (hh : 0 ≤ h) :
    (fun z => (cf.atTime h z - cg.atTime h z) + (ch.atTime h z - ck.atTime h z))
      =O[𝓝 0] fun z => ‖z‖^(n+3) := by
  have hr : Tendsto (fun p : (X × X) × ℝ => ‖p.1‖) (phaseBounds X h) (𝓝 0) :=
    tendsto_norm_zero.comp tendsto_fst
  have f := track_linear cf af.contDiff f0 h
  have g := track_linear cg ag.contDiff g0 h
  have a := track_linear ch ah.contDiff h0 h
  have b := track_linear ck ak.contDiff k0 h
  have e := track_difference cf cg af.contDiff ag.contDiff f0 g0 fg h
  have i := track_difference ch ck ah.contDiff ak.contDiff h0 k0 hk h
  have gk : (fun x => G x - K x) =O[𝓝 0] fun x => ‖x‖^3 :=
    (gp.sub kp).congr_left fun x => by abel
  have j := track_difference cg ck ag.contDiff ak.contDiff g0 k0 gk h
  have u := uniform_comp (m := 2) hr ((af 0 (mem_univ _)).sub (P.analyticAt 0)) fp f g e
  have v := uniform_comp (m := 2) hr ((ah 0 (mem_univ _)).sub (P.analyticAt 0)) hp a b i
  have w := uniform_comp hr ((af 0 (mem_univ _)).sub (ag 0 (mem_univ _))) fg g b j
  have r := (bal.comp_tendsto (b.trans_tendsto hr)).trans (b.norm_left.pow (n+3))
  rw [show 2 + (n+1) = n+3 by omega] at u v
  let E := fun z t => (cf.flow z t - cg.flow z t) + (ch.flow z t - ck.flow z t)
  let R := fun p => (F (track cf p) - G (track cg p)) + (H (track ch p) - K (track ck p))
    - P ((track cf p - track cg p) + (track ch p - track ck p))
  refine propagate (E := E) (R := R) (P := P) hh ?_ ?_ ?_
  · intro z
    simp [E, Complete.start]
  · intro z t
    have q := ((cf.solves z t).sub (cg.solves z t)).add ((ch.solves z t).sub (ck.solves z t))
    simpa only [E,R,track,Flight.field,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
      Prod.snd_sub,Prod.mk_sub_mk,Prod.mk_add_mk,add_sub_cancel] using q
  · refine (((u.add v).add w).add r).congr_left ?_
    intro p
    simp only [R, Function.comp_apply, Pi.sub_apply, map_add, map_sub]
    abel

assert_kernel_only paired_flow
end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
