import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteDerivative

/-!
# Reversal along the vertical chord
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

variable {Q R : X × X → X} {a : ℝ → X}

omit [FiniteDimensional ℝ X] in
theorem pure_ray (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R) (hj : AtRest n Q R)
    (ha : a =O[𝓝 0] fun s => s) :
    (fun s => Q (a s,0) - R (a s,0)) =o[𝓝 0] fun s => s^n := by
  have e := jet_sub_isLittleO (f := fun x => Q (x,0)) (g := fun x => R (x,0))
    (by fun_prop) (by fun_prop) hj
  exact (e.comp_tendsto (ha.trans_tendsto tendsto_id)).trans_isBigO (ha.norm_left.pow _)

omit [FiniteDimensional ℝ X] in
theorem double_ray (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R) (hj : AtRest n Q R)
    (q0 : Q 0 = 0) (r0 : R 0 = 0) (x : X) :
    (fun s : ℝ => Q (Q (s • x,0),0) - R (R (s • x,0),0)) =o[𝓝 0] fun s => s^n := by
  let g := fun x => R (x,0)
  have dg : ContDiff ℝ 1 g := by
    have h : ContDiff ℝ 1 R := hr.of_le (by simp)
    unfold g
    fun_prop
  have a := zero_linear (g := fun x => Q (x,0))
    (by have d := (contDiff_infty_iff_fderiv.mp hq).1; fun_prop) q0 x
  have b := zero_linear (dg.differentiable one_ne_zero 0) r0 x
  have t := ((dg.hasStrictFDerivAt one_ne_zero (x := 0)).isBigO_sub.comp_tendsto
    ((a.trans_tendsto tendsto_id).prodMk_nhds (b.trans_tendsto tendsto_id)))
  exact (pure_ray hq hr hj a).triangle (t.trans_isLittleO (pure_ray hq hr hj (ray_linear x)))


theorem chord (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (wf : Work F U)
    (h : ℝ) (x : X) :
    let z := (x,(0:X))
    let y := hc.atTime h z
    let Q := posMap hc h
    ((VBlock Q z).adjoint + VBlock Q (Q z,0)) y.2 =
      (2:ℝ) • (Q (Q z,0) - x) - error Q (rev y,(0,y.2)) (0,y.2) (0,y.2) (0,y.2) := by
  intro z y Q
  have a : rev y + (0,y.2) = (Q z,0) := by simp [Q,posMap,rev,y,Prod.mk_add_mk]
  have b : Q (rev y) = x := congrArg Prod.fst (Census.reversible hc af.contDiff h z)
  have e := trapezoid (Q := Q) (posMap_analytic hc af h).contDiff (rev y) ((0:X),y.2)
  rw [a,b] at e
  have d : VBlock Q (rev y) = (VBlock Q z).adjoint := vblock_dual hc af wf h z
  rw [← d,← e,sub_sub_cancel]
  rfl

theorem rev_tendsto (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0)
    (h : ℝ) (x : X) :
    Tendsto (fun s : ℝ => rev (hc.atTime h (s • x,0))) (𝓝 0) (𝓝 0) := by
  have ct := (hc.analytic_atTime af h).continuous
  have cy : Continuous (fun s : ℝ => rev (hc.atTime h (s • x,0))) := by unfold rev; fun_prop
  simpa [rev,still hc af.contDiff f0] using cy.tendsto 0

theorem chord_difference (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (wf : Work F U) (wg : Work G V) (f0 : F 0 = 0) (g0 : G 0 = 0)
    (hp : AtRest (j+4) (posMap hc h) (posMap hg h)) (x : X)
    (hv : (fun s : ℝ => (hc.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hu : (fun s : ℝ => (hg.atTime h (s • x,0)).2) =O[𝓝 0] fun s => s^3)
    (hj : j = 3 ∨ (j = 5 ∧ MatchAt 3 (posMap hc h) (posMap hg h) ∧
      (fun s : ℝ => (hc.atTime h (s • x,0)).2 - (hg.atTime h (s • x,0)).2)
        =o[𝓝 0] fun s => s^3)) :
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
  have b := remainder_diff (j := j) hq hr (rev_tendsto hc af f0 h x) (rev_tendsto hg ag g0 h x)
    ((isBigO_zero _ _).prod_left hv) ((isBigO_zero _ _).prod_left hu)
    (hj.imp_right fun ⟨e,k,l⟩ => ⟨e,k,((isLittleO_zero _ _).prod_left l).congr_left
      fun s => by simp [Prod.mk_sub_mk]⟩)
  refine (((a.const_smul_left (2:ℝ)).sub b)).congr_left fun s => ?_
  dsimp only [Pi.smul_apply,remainder]
  rw [chord hc af wf h (s • x),chord hg ag wg h (s • x)]
  simp only [smul_sub]
  abel

assert_kernel_only pure_ray
assert_kernel_only double_ray
assert_kernel_only chord
assert_kernel_only rev_tendsto
assert_kernel_only chord_difference

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
