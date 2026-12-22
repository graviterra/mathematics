import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteGain

/-!
# What the strip determines on each reversed chord
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {U V : X → ℝ}
  {hc : Complete F} {hg : Complete G} {h : ℝ} {j m n : ℕ} {x : X}

variable {Q R : X × X → X} {a b : ℝ → X}

def VBlock (Q : X × X → X) (z : X × X) : X →L[ℝ] X :=
  (fderiv ℝ Q z).comp (ContinuousLinearMap.inr ℝ X X)

omit [FiniteDimensional ℝ X] in
theorem vblock_cont (hq : ContDiff ℝ ∞ Q) : ContDiff ℝ 1 (VBlock Q) :=
  (show ContDiff ℝ 1 (fderiv ℝ Q) from (contDiff_infty_iff_fderiv.mp hq).2.of_le (by simp)).clm_comp
    contDiff_const

omit [FiniteDimensional ℝ X] in
theorem vblock_strip (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (hj : Strip n Q R) (ha : a =O[𝓝 0] fun s => s) :
    (fun s => VBlock Q (a s,0) - VBlock R (a s,0)) =o[𝓝 0] fun s => s^n := by
  have dq := (contDiff_infty_iff_fderiv.mp hq).2
  have dr := (contDiff_infty_iff_fderiv.mp hr).2
  have e := jet_sub_isLittleO (f := fun x => fderiv ℝ Q (x,0))
    (g := fun x => fderiv ℝ R (x,0)) (by fun_prop) (by fun_prop) hj
  have z := (e.comp_tendsto (ha.trans_tendsto tendsto_id)).trans_isBigO (ha.norm_left.pow _)
  let L := (ContinuousLinearMap.compL ℝ X (X × X) X).flip (ContinuousLinearMap.inr ℝ X X)
  have v := (L.isBigO_comp _ _).trans_isLittleO z
  refine v.congr_left fun s => ?_
  rw [Function.comp_apply,map_sub]
  rfl

omit [FiniteDimensional ℝ X] in
theorem vblock_outer (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (hj : Strip n Q R) (ha : a =O[𝓝 0] fun s => s) (hb : b =O[𝓝 0] fun s => s)
    (he : (fun s => a s - b s) =o[𝓝 0] fun s => s^n) :
    (fun s => VBlock Q (a s,0) - VBlock R (b s,0)) =o[𝓝 0] fun s => s^n := by
  have h : ContDiff ℝ 1 (fun x => VBlock R (x,0)) :=
    (vblock_cont hr).comp (show ContDiff ℝ 1 (fun x : X => (x,(0:X))) by fun_prop)
  have u := ((h.hasStrictFDerivAt one_ne_zero (x := 0)).isBigO_sub.comp_tendsto
    ((ha.trans_tendsto tendsto_id).prodMk_nhds (hb.trans_tendsto tendsto_id)))
  exact (vblock_strip hq hr hj ha).triangle (u.trans_isLittleO he)

theorem vblock_dual (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (wf : Work F U)
    (h : ℝ) (z : X × X) : VBlock (posMap hc h) (rev (hc.atTime h z)) =
      (VBlock (posMap hc h) z).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [real_inner_comm,real_inner_comm (VBlock (posMap hc h) z y) x]
  exact dual hc af wf h z y x

theorem vblock_close (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (wf : Work F U) (f0 : F 0 = 0)
    (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3) :
    let Q := posMap hc h
    (fun s : ℝ => VBlock Q (Q (s • x,0),0) - (VBlock Q (s • x,0)).adjoint)
      =O[𝓝 0] fun s => s^3 := by
  intro Q
  let y := fun s : ℝ => rev (hc.atTime h (s • x,0))
  let a := fun s : ℝ => (Q (s • x,0),(0:X))
  have ct := (hc.analytic_atTime af h).continuous
  have hy : Tendsto y (𝓝 0) (𝓝 0) := by
    have cy : Continuous y := by unfold y rev; fun_prop
    simpa [y,rev,still hc af.contDiff f0] using cy.tendsto 0
  have ha : Tendsto a (𝓝 0) (𝓝 0) := by
    have ca : Continuous a := by unfold a Q posMap; fun_prop
    simpa [a,Q,posMap,still hc af.contDiff f0] using ca.tendsto 0
  have b : (fun s => a s - y s) =O[𝓝 0] fun s => s^3 :=
    ((isBigO_zero _ _).prod_left hv).congr_left fun s => by
      simp [a,Q,posMap,y,rev,Prod.mk_sub_mk]
  have d := vblock_cont (posMap_analytic hc af h).contDiff
  have u := ((d.hasStrictFDerivAt one_ne_zero (x := 0)).isBigO_sub.comp_tendsto
    (ha.prodMk_nhds hy)).trans b
  refine u.congr_left fun s => ?_
  change VBlock Q (a s) - VBlock Q (y s) = _
  rw [show VBlock Q (y s) = _ from vblock_dual hc af wf h (s • x,0)]

assert_kernel_only VBlock
assert_kernel_only vblock_cont
assert_kernel_only vblock_strip
assert_kernel_only vblock_outer
assert_kernel_only vblock_dual
assert_kernel_only vblock_close

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
