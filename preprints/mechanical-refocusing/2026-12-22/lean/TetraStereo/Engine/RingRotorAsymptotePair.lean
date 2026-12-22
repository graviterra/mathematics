import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteTrack
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact work of the nonlinear part against a refocusing linear mode
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ} 
variable {A T : X →L[ℝ] X} {h s b K σ : ℝ} {p d : X}


variable {w u : ℝ → X}


/-- The linear response has zero displacement at both endpoints.
The final velocity of that response tests only the final position
of the nonlinear motion. -/
theorem Offset.balance (o : Offset F A b) (hf : Continuous F) (hh : 0 ≤ h)
    (mw : Motion A w u) (hw : w 0 = 0) (he : w h = 0) (m : Motion F q v) :
    (∫ t in (0:ℝ)..h, ⟪w t,F (q t)-A (q t)⟫_ℝ) = ⟪u 0,q 0⟫_ℝ - ⟪u h,q h⟫_ℝ := by
  let W := fun t => ⟪w t,v t⟫_ℝ - ⟪u t,q t⟫_ℝ
  have dw (t : ℝ) : HasDerivAt W ⟪w t,F (q t)-A (q t)⟫_ℝ t := by
    convert ((mw.position t).inner ℝ (m.velocity t)).sub
      ((mw.velocity t).inner ℝ (m.position t)) using 1
    rw [o.paired,inner_sub_right]
    ring
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (mw.position t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (m.position t).continuousAt
  have cg : Continuous (fun t => ⟪w t,F (q t)-A (q t)⟫_ℝ) :=
    cw.inner ((hf.comp cq).sub (A.continuous.comp cq))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dw t)
    (cg.continuousOn.intervalIntegrable_of_Icc hh)]
  simp only [W,hw,he,inner_zero_left]
  ring

/-- A lower bound on the virial of the bounded correction. The
detector T may vanish on a large subspace and σ may have either sign. -/
def Detects (F : X → X) (A T : X →L[ℝ] X) (σ K : ℝ) :=
  ∀ z : X, ‖T z‖ ≤ σ * ⟪z,F z-A z⟫_ℝ + K

theorem Detects.lower (g : Detects F A T σ K) (o : Offset F A b)
    (hC : ‖x - s • y‖ ≤ C) :
    |s| * ‖T y‖ ≤ s * σ * ⟪y,F x-A x⟫_ℝ + (K + ‖T‖*C + |σ| * (C*b)) := by
  have h1 := (T.le_opNorm (x - s • y)).trans (mul_le_mul_of_nonneg_left hC (norm_nonneg _))
  rw [map_sub,map_smul,norm_sub_rev] at h1
  have h2 := norm_le_norm_sub_add (s • T y) (T x)
  rw [norm_smul,Real.norm_eq_abs] at h2
  have h3 := (abs_real_inner_le_norm (x-s • y) (F x-A x)).trans
    (mul_le_mul hC (o.bound x) (norm_nonneg _) ((norm_nonneg _).trans hC))
  have h4 : σ * ⟪x-s • y,F x-A x⟫_ℝ ≤ |σ| * (C*b) := (le_abs_self (σ * ⟪x-s • y,F x-A x⟫_ℝ)).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  rw [inner_sub_left,real_inner_smul_left] at h4
  linarith only [h1,h2,h4,g x]

assert_kernel_only Offset.balance
assert_kernel_only Detects.lower

end TetraStereo.Engine.RingSaddle.Passage
end
