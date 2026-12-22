import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteResult

/-!
# Uniform estimates along the reversed velocity segments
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

def along := (𝓝 (0:ℝ)) ×ˢ 𝓟 (Icc (0:ℝ) 1)

def path (a : ℝ → E × E) (p : ℝ × ℝ) : E × E :=
  ((a p.1).1, -(a p.1).2 + p.2 • (a p.1).2)

theorem path_bound (ha : a =O[𝓝 0] u) :
    path a =O[along] fun p => u p.1 := by
  refine IsBigO.trans ?_ (ha.comp_tendsto (show Tendsto Prod.fst along (𝓝 0) from tendsto_fst))
  refine IsBigO.of_bound 1 (eventually_prod_principal_iff.mpr ?_)
  refine Eventually.of_forall fun s t ht => ?_
  have h : ‖t-1‖ ≤ (1:ℝ) := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  dsimp only [path,Function.comp_apply]
  rw [one_mul,Prod.norm_def,neg_add_eq_sub,show t • (a s).2 - (a s).2 =
    (t-1) • (a s).2 by rw [sub_smul,one_smul]]
  dsimp only
  rw [norm_smul]
  exact max_le (norm_fst_le _) ((mul_le_of_le_one_left (norm_nonneg _) h).trans (norm_snd_le _))

theorem path_difference (hab : (fun s => a s - b s) =O[𝓝 0] u) :
    (fun p => path a p - path b p) =O[along] fun p => u p.1 := by
  refine (path_bound hab).congr_left fun p => ?_
  simp only [path,Prod.fst_sub,Prod.snd_sub,Prod.mk_sub_mk,smul_sub]
  congr 1
  abel

theorem integrate_small {f : ℝ → ℝ → Y}
    (hs : (fun p => f p.1 p.2) =o[along] fun p => u p.1) :
    (fun s => ∫ t in (0:ℝ)..1, (t^2-t) • f s t) =o[𝓝 0] u := by
  refine isLittleO_iff.mpr (fun c hc => ?_)
  filter_upwards [eventually_prod_principal_iff.mp (hs.def hc)] with s h
  have e : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖(t^2-t) • f s t‖ ≤ c*‖u s‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have k : ‖t^2-t‖ ≤ (1:ℝ) := by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> nlinarith [ht.1,ht.2]
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) k).trans (h t ⟨ht.1.le,ht.2⟩)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const e

assert_kernel_only along
assert_kernel_only path
assert_kernel_only path_bound
assert_kernel_only path_difference
assert_kernel_only integrate_small

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
