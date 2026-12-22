import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteTrap

/-!
# Comparing a pair of shrinking chords
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Q R : E → Y}
  {A B : ℝ → E →L[ℝ] Y} {a b u v : ℝ → E} {m n j : ℕ}

theorem apply_bound (ha : A =O[𝓝 0] fun s => s^m) (hu : u =O[𝓝 0] fun s => s^n) :
    (fun s => A s (u s)) =O[𝓝 0] fun s => s^(m+n) := by
  simp only [pow_add]
  exact IsBigO.trans (IsBigO.of_norm_le fun s => (A s).le_opNorm _) (ha.norm_left.mul hu.norm_left)

theorem apply_small (ha : A =o[𝓝 0] fun s => s^m) (hu : u =O[𝓝 0] fun s => s^n) :
    (fun s => A s (u s)) =o[𝓝 0] fun s => s^(m+n) := by
  simp only [pow_add]
  exact IsBigO.trans_isLittleO (IsBigO.of_norm_le fun s => (A s).le_opNorm _)
    (ha.norm_left.mul_isBigO hu.norm_left)

theorem apply_small' (ha : A =O[𝓝 0] fun s => s^m) (hu : u =o[𝓝 0] fun s => s^n) :
    (fun s => A s (u s)) =o[𝓝 0] fun s => s^(m+n) := by
  simp only [pow_add]
  exact IsBigO.trans_isLittleO (IsBigO.of_norm_le fun s => (A s).le_opNorm _)
    (ha.norm_left.mul_isLittleO hu.norm_left)

theorem apply_diff (ha : B =O[𝓝 0] fun s => s^m)
    (he : (fun s => A s - B s) =o[𝓝 0] fun s => s^m)
    (hu : u =O[𝓝 0] fun s => s^n)
    (hd : (fun s => u s-v s) =o[𝓝 0] fun s => s^n) :
    (fun s => A s (u s) - B s (v s)) =o[𝓝 0] fun s => s^(m+n) := by
  refine ((apply_small he hu).add (apply_small' ha hd)).congr_left ?_
  intro s
  rw [ContinuousLinearMap.sub_apply,map_sub,sub_add_sub_cancel]

variable [CompleteSpace Y]

def remainder (Q : E → Y) (a u : ℝ → E) (s : ℝ) :=
  error Q (a s,u s) (u s) (u s) (u s)

theorem error_limit (hq : ContDiff ℝ ∞ Q) (ha : Tendsto a (𝓝 0) (𝓝 0))
    (hu : u =O[𝓝 0] fun s => s^3) :
    Tendsto (fun s => error Q (a s,u s)) (𝓝 0) (𝓝 (error Q 0)) := by
  have ht : Tendsto (fun s : ℝ => s^3) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id'.pow 3).tendsto (0:ℝ)
  exact ((error_cont hq).tendsto 0).comp (ha.prodMk_nhds (hu.trans_tendsto ht))

theorem remainder_bound (hq : ContDiff ℝ ∞ Q) (ha : Tendsto a (𝓝 0) (𝓝 0))
    (hu : u =O[𝓝 0] fun s => s^3) :
    remainder Q a u =O[𝓝 0] fun s => s^9 := by
  have hb : (fun s => error Q (a s,u s)) =O[𝓝 0] fun s => s^(0:ℕ) := by
    simpa only [pow_zero] using (error_limit hq ha hu).isBigO_one (F := ℝ)
  exact apply_bound (apply_bound (apply_bound hb hu) hu) hu

theorem remainder_diff (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R)
    (ha : Tendsto a (𝓝 0) (𝓝 0)) (hb : Tendsto b (𝓝 0) (𝓝 0))
    (hu : u =O[𝓝 0] fun s => s^3) (hv : v =O[𝓝 0] fun s => s^3)
    (hj : j = 3 ∨ (j = 5 ∧ MatchAt 3 Q R ∧ (fun s => u s-v s) =o[𝓝 0] fun s => s^3)) :
    (fun s => remainder Q a u s - remainder R b v s) =o[𝓝 0] fun s => s^(j+4) := by
  rcases hj with rfl|⟨rfl,h,hd⟩
  · exact ((remainder_bound hq ha hu).sub (remainder_bound hr hb hv)).trans_isLittleO
      (isLittleO_pow_pow (by decide : 3+4 < 9))
  have bound : (fun s => error R (b s,v s)) =O[𝓝 0] fun s => s^(0:ℕ) := by
    simpa only [pow_zero] using (error_limit hr hb hv).isBigO_one (F := ℝ)
  have diff : (fun s => error Q (a s,u s)-error R (b s,v s)) =o[𝓝 0] fun s => s^(0:ℕ) := by
    rw [show (fun s : ℝ => s^0) = (fun _ => (1:ℝ)) by simp,isLittleO_one_iff]
    simpa only [error_eq h,sub_self] using
      (error_limit hq ha hu).sub (error_limit hr hb hv)
  have e₁ := apply_diff bound diff hu hd
  have e₂ := apply_diff (apply_bound bound hv) e₁ hu hd
  have e₃ := apply_diff (apply_bound (apply_bound bound hv) hv) e₂ hu hd
  exact e₃

assert_kernel_only apply_bound
assert_kernel_only apply_small
assert_kernel_only apply_small'
assert_kernel_only apply_diff
assert_kernel_only remainder
assert_kernel_only error_limit
assert_kernel_only remainder_bound
assert_kernel_only remainder_diff

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
