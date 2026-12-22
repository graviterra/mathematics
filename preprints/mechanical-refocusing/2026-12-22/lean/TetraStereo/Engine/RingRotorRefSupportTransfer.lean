import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportIntegral

/-!
# Extract a single scalar product integral from the tensor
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

theorem JetForm.raw_zero {d : X → X} (g : JetForm d m)
    {B : ℝ → X →L[ℝ] X} (cont : ∀ x, Continuous (fun t => B t x))
    {f : ℝ → ℝ} (cf : Continuous f) {h : ℝ} {z y : X}
    (e : ∀ x, (∫ t in (0:ℝ)..h, f t * ⟪z,fderiv ℝ d (B t x) y⟫_ℝ) = 0)
    {v : Fin m → X} (ne : (g.D.curryLeft z).curryLeft y v ≠ 0)
    (c : Fin m → ℝ → ℝ) (hc : ∀ i t, B t (v i) = c i t • v i) :
    (∫ t in (0:ℝ)..h, f t * ∏ i, c i t) = 0 := by
  let T := (g.D.curryLeft z).curryLeft y
  have hz (x : X) : (∫ t in (0:ℝ)..h, f t * T (fun _ => B t x)) = 0 := by
    apply mul_left_cancel₀ (show ((m:ℝ)+1) ≠ 0 from by positivity)
    rw [mul_zero, ← intervalIntegral.integral_const_mul]
    refine Eq.trans ?_ (e x)
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [T]
    rw [← g.second,mul_left_comm]
  have p : Sym T := (g.sym.curry z).curry y
  have q := p.integral_zero cont cf hz v
  apply mul_right_cancel₀ ne
  rw [zero_mul, ← intervalIntegral.integral_mul_const]
  refine Eq.trans ?_ q
  apply intervalIntegral.integral_congr
  intro t _
  simp_rw [hc]
  rw [T.map_smul_univ (fun i => c i t) v, smul_eq_mul,mul_assoc]

assert_kernel_only JetForm.raw_zero

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
