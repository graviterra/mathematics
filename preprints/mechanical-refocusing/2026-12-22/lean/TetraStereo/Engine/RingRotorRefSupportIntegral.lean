import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportExpansion

/-!
# Polarization commutes with the response integral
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
    [FiniteDimensional ℝ X] {m : ℕ} {D : X [×m]→L[ℝ] ℝ}

theorem Sym.integral_zero (sym : Sym D) {B : ℝ → X →L[ℝ] X}
    (cont : ∀ x, Continuous (fun t => B t x)) {f : ℝ → ℝ} (cf : Continuous f)
    {h : ℝ} (e : ∀ x, (∫ t in (0:ℝ)..h, f t * D (fun _ => B t x)) = 0)
    (v : Fin m → X) : (∫ t in (0:ℝ)..h, f t * D (fun i => B t (v i))) = 0 := by
  let G := fun t => D.compContinuousLinearMap (fun _ => B t)
  let L := fun v : Fin m → X => ∫ t in (0:ℝ)..h, f t * G t v
  have cv (v : Fin m → X) : Continuous (fun t => f t * G t v) :=
    cf.mul ((map_continuous D).comp (continuous_pi fun i => cont (v i)))
  have add (v : Fin m → X) (i : Fin m) (x y : X) : L (Function.update v i (x+y)) =
      L (Function.update v i x) + L (Function.update v i y) := by
    unfold L
    simp_rw [ContinuousMultilinearMap.map_update_add,mul_add]
    exact intervalIntegral.integral_add ((cv _).intervalIntegrable _ _)
      ((cv _).intervalIntegrable _ _)
  have sm (v : Fin m → X) (i : Fin m) (s : ℝ) (x : X) : L (Function.update v i (s • x)) =
      s • L (Function.update v i x) := by
    unfold L
    simp_rw [ContinuousMultilinearMap.map_update_smul,smul_eq_mul,mul_left_comm (f _ ) s]
    rw [intervalIntegral.integral_const_mul]
  let M : MultilinearMap ℝ (fun _ : Fin m => X) ℝ := MultilinearMap.mk' L add sm
  let T : X [×m]→L[ℝ] ℝ := ⟨M,continuous_form M⟩
  have s : Sym T := by
    intro v σ
    change (∫ t in (0:ℝ)..h, f t * D (fun i => B t (v (σ i)))) =
      ∫ t in (0:ℝ)..h, f t * D (fun i => B t (v i))
    exact intervalIntegral.integral_congr (fun t _ =>
      congrArg (f t * ·) (sym (fun i => B t (v i)) σ))
  exact s.vanish e v

assert_kernel_only Sym.integral_zero

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
