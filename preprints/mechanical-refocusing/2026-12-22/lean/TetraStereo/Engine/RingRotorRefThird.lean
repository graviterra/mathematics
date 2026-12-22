import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCoefficient

/-!
# Exact scalar cubic factorization without a trajectory expansion
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

open MeasureTheory
variable {s : ℝ}

variable {P : X →L[ℝ] X} {N : ℝ → X → X}


/-- The arrival reading along the terminal velocity of the refocusing probe.
This is an exact identity at every launch amplitude. -/
theorem Cubic.exact_reading (c : Cubic F P A T N) (hc : Complete F)
    (ha : AnalyticOnNhd ℝ F univ) (hu : Work F U) (hh : 0 ≤ h)
    (mw : Motion P w u) (hw : w 0 = 0) (he : w h = 0) (s : ℝ) :
    ⟪u h,(hc.atTime h (0,s • u 0)).1⟫_ℝ = s^3 * coefficient3 hc h (u 0) w N s := by
  have hf : ContDiff ℝ 1 F := ha.contDiff
  have hp := derivative_symmetric hu hf (c.derivative hf)
  have e := probe_balance hp hf.continuous hh mw hw he (hc.run (0,s • u 0))
    (by rw [hc.start])
  refine e.trans ?_
  rw [coefficient3,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change ⟪w t,P (hc.atTime t (0,s • u 0)).1 - F (hc.atTime t (0,s • u 0)).1⟫_ℝ =
    s^3 * ⟪w t,N s (divided hc (u 0) s t)⟫_ℝ
  rw [divided_exact hc ha c.still,c.expands,map_smul,sub_sub_cancel,real_inner_smul_right]

/-- The orientation of the cubic drift cannot be changed by cancellation
among positive-rest bonds. -/
theorem Cubic.leading (c : Cubic F P A T N) (hc : Complete F)
    (ha : AnalyticOnNhd ℝ F univ) (hu : Work F U) (hh : 0 < h)
    (mw : Motion P w u) (hw : w 0 = 0) (he : w h = 0)
    (hn : ∃ t ∈ Icc 0 h, T (w t) ≠ 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ 0 < g 0 ∧
      g 0 = (∫ t in (0:ℝ)..h, ⟪w t,N 0 (w t)⟫_ℝ) ∧
      ∀ s : ℝ, ⟪u h,(hc.atTime h (0,s • u 0)).1⟫_ℝ = s^3 * g s := by
  have hv := c.coefficient_zero hc ha mw hw h
  exact ⟨_,c.coefficient_continuous hc ha mw h,hv.symm ▸ c.integral_positive mw hh hn,
    hv,c.exact_reading hc ha hu hh.le mw hw he⟩

assert_kernel_only Cubic.exact_reading
assert_kernel_only Cubic.leading

end TetraStereo.Engine.RingSaddle.Passage
end
