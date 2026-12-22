import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportAverage

/-!
# Error comparison gains five orders beyond the first force discrepancy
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

theorem apply_recur {A B : ℝ → E →L[ℝ] Y} {u v : ℝ → E} {m : ℕ}
    (ha : B =O[𝓝 0] fun s => s^m)
    (he : (fun s => A s - B s) =o[𝓝 0] fun s => s^(n+m))
    (hu : u =O[𝓝 0] fun s => s^3)
    (hd : (fun s => u s-v s) =o[𝓝 0] fun s => s^(n+3)) :
    (fun s => A s (u s) - B s (v s)) =o[𝓝 0] fun s => s^(n+(m+3)) := by
  have k := apply_small' ha hd
  rw [show m+(n+3)=n+m+3 by omega] at k
  rw [← add_assoc]
  refine ((apply_small he hu).add k).congr_left fun s => ?_
  rw [ContinuousLinearMap.sub_apply,map_sub,sub_add_sub_cancel]

variable [CompleteSpace Y]

theorem triple_diff (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (hj : MatchAt (n+3) Q R)
    (ha : a =O[𝓝 0] fun s => s) (hb : b =O[𝓝 0] fun s => s)
    (he : (fun s => a s-b s) =O[𝓝 0] fun s => s^(n+4))
    (hu : (fun s => (a s).2) =O[𝓝 0] fun s => s^3)
    (hv : (fun s => (b s).2) =O[𝓝 0] fun s => s^3) :
    let u := fun s => ((0:E),(a s).2)
    let v := fun s => ((0:E),(b s).2)
    (fun s => error Q (segment (a s)) (u s) (u s) (u s) -
      error R (segment (b s)) (v s) (v s) (v s)) =o[𝓝 0] fun s => s^(n+4+4) := by
  intro u v
  have su : u =O[𝓝 0] fun s => s^3 := (isBigO_zero _ _).prod_left hu
  have sv : v =O[𝓝 0] fun s => s^3 := (isBigO_zero _ _).prod_left hv
  have d : (fun s => u s-v s) =o[𝓝 0] fun s => s^(n+3) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_norm_le ?_)
      (he.norm_left.trans_isLittleO (isLittleO_pow_pow (by omega : n+3<n+4)))
    intro s
    simp [u,v,Prod.mk_sub_mk,Prod.norm_def]
  have k : (fun s => error R (segment (b s))) =O[𝓝 0] fun s => s^(0:ℕ) := by
    have ca : Continuous (segment (E := E)) := by unfold segment; fun_prop
    simpa only [pow_zero,Function.comp_def] using
      (((error_cont hr).comp ca).continuousAt.tendsto.comp (hb.trans_tendsto tendsto_id)).isBigO_one
        (F := ℝ)
  have e := average_diff hq hr hj ha hb he
  have e₁ := apply_recur (n := n) k e su d
  have e₂ := apply_recur (n := n) (apply_bound k sv) e₁ su d
  have e₃ := apply_recur (n := n) (apply_bound (apply_bound k sv) sv) e₂ su d
  exact e₃.trans_isBigO (isLittleO_pow_pow (by omega : n+4+4<n+(0+3+3+3))).isBigO

assert_kernel_only apply_recur
assert_kernel_only triple_diff

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
