import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportUniform

/-!
# Uniform Peano estimates for the trilinear remainder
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

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : ℝ → E × E} {u : ℝ → ℝ} {Q R : E × E → Y} {n : ℕ}

theorem path_compare (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (hj : MatchAt n Q R)
    (ha : a =O[𝓝 0] fun s => s) (hb : b =O[𝓝 0] fun s => s)
    (he : (fun s => a s-b s) =O[𝓝 0] fun s => s^(n+4)) :
    (fun p => Q (path a p) - R (path b p)) =o[along] fun p => p.1^n := by
  have h : Tendsto Prod.fst along (𝓝 (0:ℝ)) := tendsto_fst
  have x := path_bound ha
  have y := path_bound hb
  have z := path_difference he
  have p := x.trans_tendsto h
  have q := y.trans_tendsto h
  have s := ((jet_sub_isLittleO hq hr hj).comp_tendsto p).trans_isBigO (x.norm_left.pow n)
  have t := ((hr.hasStrictFDerivAt (by simp) (x := 0)).isBigO_sub.comp_tendsto
    (p.prodMk_nhds q)).trans z
  exact s.triangle (t.trans_isLittleO ((isLittleO_pow_pow (by omega : n < n+4)).comp_tendsto h))

def segment (x : E × E) := ((x.1,-x.2),((0:E),x.2))

set_option synthInstance.maxHeartbeats 160000 in
theorem average_diff (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (hj : MatchAt (n+3) Q R)
    (ha : a =O[𝓝 0] fun s => s) (hb : b =O[𝓝 0] fun s => s)
    (he : (fun s => a s-b s) =O[𝓝 0] fun s => s^(n+4)) :
    (fun s => error Q (segment (a s)) - error R (segment (b s))) =o[𝓝 0] fun s => s^n := by
  have q := (contDiff_infty_iff_fderiv.mp hq).2
  have r := (contDiff_infty_iff_fderiv.mp hr).2
  have q' := (contDiff_infty_iff_fderiv.mp q).2
  have r' := (contDiff_infty_iff_fderiv.mp r).2
  have d := jet_fderiv_eq (n := n) (jet_fderiv_eq (n := n+1) (jet_fderiv_eq (n := n+2) hj))
  have k := path_compare (contDiff_infty_iff_fderiv.mp q').2
    (contDiff_infty_iff_fderiv.mp r').2 d ha hb he
  refine (integrate_small (f := fun s t => fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (path a (s,t)) -
    fderiv ℝ (fderiv ℝ (fderiv ℝ R)) (path b (s,t))) k).congr_left fun s => ?_
  have i : Continuous (integrand Q (segment (a s))) :=
    (integrand_cont hq).comp (continuous_const.prodMk continuous_id')
  have j : Continuous (integrand R (segment (b s))) :=
    (integrand_cont hr).comp (continuous_const.prodMk continuous_id')
  rw [error,error,← intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp [integrand,path,segment,Prod.smul_mk,Prod.mk_add_mk,smul_sub]

assert_kernel_only path_compare
assert_kernel_only segment
assert_kernel_only average_diff

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
