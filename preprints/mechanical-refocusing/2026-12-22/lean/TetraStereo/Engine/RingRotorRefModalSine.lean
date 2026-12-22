import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadialExtra

/-! # Taylor bounds for the refocusing integral -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {m : ℕ} {S C R B : ℝ → ℝ} {w l a b Ω : ℝ}
open Real

private theorem increment {g d : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (d x) x)
    (gg : ∀ x, 0 ≤ x → 0 ≤ d x) (ht : 0 ≤ t) : g 0 ≤ g t := by
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (f' := d) (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => gg x (interior_subset hx))
  exact hmono (mem_Ici.mpr le_rfl) ht ht

private theorem third {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  have h := increment (g := fun y => sin y - (y-y^3/6))
    (d := fun y => cos y - (1-y^2/2))
    (fun y => by
      convert (hasDerivAt_sin y).sub ((hasDerivAt_id' y).sub
        ((hasDerivAt_pow 3 y).div_const 6)) using 1
      norm_num
      ring)
    (fun _ _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos) hx
  simpa using h

private theorem fourth {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1-x^2/2+x^4/24 := by
  have h := increment (g := fun y => 1-y^2/2+y^4/24 - cos y)
    (d := fun y => sin y - (y-y^3/6))
    (fun y => by
      convert ((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y) using 1
      norm_num
      ring)
    (fun _ ht => sub_nonneg.mpr (third ht)) hx
  simpa using h

private theorem fifth {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  have h := increment (g := fun y => y-y^3/6+y^5/120 - sin y)
    (d := fun y => 1-y^2/2+y^4/24 - cos y)
    (fun y => by
      convert (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y) using 1
      norm_num
      ring)
    (fun _ ht => sub_nonneg.mpr (fourth ht)) hx
  simpa using h

theorem sine_gap (ht : 0 ≤ t) (hl : t ≤ 1) (a : ℝ) :
    cos a * sin t ≤ t - 19*t^3/120 := by
  have hz : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht (hl.trans (by linarith [two_le_pi]))
  have hu := mul_le_of_le_one_left hz (cos_le_one a)
  have hs := pow_le_pow_left₀ ht hl 2
  nlinarith only [hu,fifth ht,mul_le_mul_of_nonneg_left hs (pow_nonneg ht 3)]

assert_kernel_only sine_gap
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
