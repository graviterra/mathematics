import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalBounds

/-! # At a zero of the impulse, reversing a resting launch tests the outgoing velocity -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem cubic_v (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hh : 0 ≤ h) (m : Motion P q p) (q0 : q 0 = 0) (p0 : p 0 = x) (qh : q h = 0) :
    (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3 := by
  have hl (s : ℝ) : ((complete_linear P).atTime h (s • x,0)).2 = 0 := by
    have a : Motion P (fun t => s • p t) (fun t => s • P (q t)) :=
      ⟨fun t => ((shift m).position t).const_smul s,fun t => by
        rw [map_smul]; exact ((shift m).velocity t).const_smul s⟩
    simpa [Complete.atTime, q0,p0,qh] using congrArg Prod.snd
      ((complete_linear P).actual P.contDiff a h)
  have e := hc.atTime_sub_isBigO (complete_linear P) af.contDiff P.contDiff c.still (map_zero _)
    c.sub_isBigO_three hh
  have a := ray_linear (x,(0:X))
  have b := (e.comp_tendsto (a.trans_tendsto tendsto_id)).trans (a.norm_left.pow 3)
  apply IsBigO.trans (g := fun s : ℝ => ‖hc.atTime h (s • (x,(0:X))) -
    (complete_linear P).atTime h (s • (x,(0:X)))‖) _ b.norm_left
  apply IsBigO.of_norm_le
  intro s
  simpa [Prod.smul_mk,hl] using norm_snd_le
    (hc.atTime h (s • (x,(0:X))) - (complete_linear P).atTime h (s • (x,(0:X))))

theorem reverse_return (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0)
    (x : X) (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3) :
    let Q := posMap hc h
    let z := fun s : ℝ => (s • x,(0:X))
    let y := fun s => rev (hc.atTime h (z s))
    (fun s => Q (Q (z s),0) - s • x -
      fderiv ℝ Q (y s) (0,(hc.atTime h (z s)).2)) =o[𝓝 0] fun s => s^5 := by
  intro Q z y
  let b := fun s => (Q (z s),(0:X))
  have cz : Continuous z := by unfold z; fun_prop
  have cf := (hc.analytic_atTime af h).continuous
  have a : Tendsto y (𝓝 0) (𝓝 0) := by
    have cy : Continuous y := by unfold y rev; fun_prop
    simpa [y,z,rev,still hc af.contDiff f0] using cy.tendsto 0
  have d : Tendsto b (𝓝 0) (𝓝 0) := by
    have cq := (posMap_analytic hc af h).continuous
    have cb : Continuous b := (cq.comp cz).prodMk continuous_const
    simpa [b,z,Q,posMap,still hc af.contDiff f0] using cb.tendsto 0
  have hd (s : ℝ) : b s - y s = (0,(hc.atTime h (z s)).2) := by
    simp [b,Q,posMap,y,rev,Prod.mk_sub_mk]
  have hb : (fun s => b s - y s) =O[𝓝 0] fun s => s^3 :=
    ((isBigO_zero _ _).prod_left hv).congr_left fun s => (hd s).symm
  have e (s : ℝ) : posMap hc h (y s) = s • x :=
    congrArg Prod.fst (Census.reversible hc af.contDiff h (z s))
  exact (taylor (posMap_analytic hc af h).contDiff a d hb).congr_left fun s => by
    rw [hd,e]

theorem reversed_difference (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (hj : One 4 (posMap hc h) (posMap hg h)) (x : X)
    (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hu : (fun s : ℝ => (hg.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3) :
    let z := fun s : ℝ => (s • x,(0:X))
    let b := fun s => hc.atTime h (z s)
    let d := fun s => hg.atTime h (z s)
    (fun s => fderiv ℝ (posMap hc h) (rev (b s)) (0,(b s).2) -
      fderiv ℝ (posMap hg h) (rev (d s)) (0,(d s).2)) =o[𝓝 0] fun s => s^5 := by
  have i := reverse_return hc af f0 x hv
  have j := reverse_return hg ag g0 x hu
  have k := one_double (posMap_analytic hc af h).contDiff (posMap_analytic hg ag h).contDiff
    hj (congrArg Prod.fst (still hc af.contDiff f0 h)) (congrArg Prod.fst (still hg ag.contDiff g0 h)) x
  exact (k.sub (i.sub j)).congr_left fun s => by dsimp only; abel

assert_kernel_only cubic_v
assert_kernel_only reverse_return
assert_kernel_only reversed_difference
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
