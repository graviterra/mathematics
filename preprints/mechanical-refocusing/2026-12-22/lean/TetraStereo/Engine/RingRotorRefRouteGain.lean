import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteScale

/-!
# Two additional powers from paired reversal

The endpoint sum acts as twice the transpose of the launch
derivative up to a cubic correction. Pairing with the force
difference absorbs that correction and all strip errors at once.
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

variable {d v u : ℝ → X} {C D : ℝ → X →L[ℝ] X}

omit [FiniteDimensional ℝ X] in
theorem norm_estimate {d v u e : X} (eq : ⟪d,u⟫_ℝ = ⟪v+v+e,v⟫_ℝ) :
    ‖v‖^2 ≤ ‖d‖*‖u‖ + ‖e‖^2 := by
  rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq] at eq
  have a := real_inner_le_norm d u
  have b := real_inner_le_norm (-e) v
  rw [inner_neg_left,norm_neg] at b
  nlinarith [sq_nonneg (‖v‖-‖e‖),sq_nonneg ‖v‖,sq_nonneg ‖e‖]

omit [FiniteDimensional ℝ X] in
theorem gain {e : ℝ → X} (hd : d =O[𝓝 0] fun s => s^j)
    (hu : u =o[𝓝 0] fun s => s^(j+4)) (he : e =o[𝓝 0] fun s => s^(j+2))
    (eq : ∀ s, ⟪d s,u s⟫_ℝ = ⟪v s + v s + e s,v s⟫_ℝ) :
    v =o[𝓝 0] fun s => s^(j+2) := by
  have b := hd.norm_left.mul_isLittleO hu.norm_left
  have a := he.norm_left.mul_isBigO he.isBigO.norm_left
  have p : (fun s => ‖d s‖ * ‖u s‖) =o[𝓝 0] fun s => (s^(j+2))^2 :=
    b.congr_right fun s => by rw [← pow_add,← pow_mul,show j+(j+4)=(j+2)*2 by omega]
  have q : (fun s => ‖e s‖^2) =o[𝓝 0] fun s => (s^(j+2))^2 := by
    simpa only [sq] using a
  apply IsLittleO.of_norm_left
  apply IsLittleO.of_pow (n := 2) _ (by decide)
  refine IsBigO.trans_isLittleO (IsBigO.of_norm_le ?_) (p.add q)
  intro s
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_estimate (eq s)

theorem small_adjoint (h : (fun s => C s - D s) =o[𝓝 0] fun s => s^n) :
    (fun s => (C s).adjoint - (D s).adjoint) =o[𝓝 0] fun s => s^n := by
  apply IsLittleO.of_norm_left
  simpa only [← map_sub,LinearIsometryEquiv.norm_map] using h.norm_left

theorem paired_gain (hd : d =O[𝓝 0] fun s => s^j)
    (hv : (fun s => v s - C s (d s)) =o[𝓝 0] fun s => s^(j+2))
    (hb : (fun s => D s - (C s).adjoint) =O[𝓝 0] fun s => s^3)
    (hr : (fun s => ((C s).adjoint + D s) (v s)) =o[𝓝 0] fun s => s^(j+4)) :
    v =o[𝓝 0] fun s => s^(j+2) := by
  have b : (fun s => (D s).adjoint - C s) =O[𝓝 0] fun s => s^3 := by
    apply IsBigO.of_norm_left
    simpa only [map_sub,ContinuousLinearMap.adjoint_adjoint]
      using (show (fun s => (D s - (C s).adjoint).adjoint) =O[𝓝 0] fun s => s^3 from by
        apply IsBigO.of_norm_left
        simpa only [LinearIsometryEquiv.norm_map] using hb.norm_left).norm_left
  have e := (apply_bound b hd).trans_isLittleO
    (isLittleO_pow_pow (by omega : j+2 < 3+j))
  refine gain hd hr ((e.sub hv).sub hv) (fun s => ?_)
  rw [ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.sub_apply,← ContinuousLinearMap.adjoint_inner_left]
  simp only [inner_add_left,inner_sub_left]
  ring

assert_kernel_only norm_estimate
assert_kernel_only gain
assert_kernel_only small_adjoint
assert_kernel_only paired_gain

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
