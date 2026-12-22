import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesScalar
import TetraStereo.Engine.RingRotorRefStabilityPrepare

/-! # A differentiable rival on one reversing line must be harmonic -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U Z : X → ℝ} {d : X} {L M : Set ℝ} {k : ℝ} {A B : X →L[ℝ] X}

/-- The grid is read separately at every nonzero rival time. No regularity
of the force other than its origin in a differentiable potential is used. -/
theorem reversing_line (r : Split F U A B) (h₀ : F 0 = 0)
    (u : Resonance A B L d k) (hf : changesSign L k)
    (line : resonantSpace A B L ≤ Submodule.span ℝ {d})
    (hv : Work G Z) (he : observation F L = observation G M) :
    (∃ s ∈ M, s ≠ 0) ∧ ∀ s ∈ M, s ≠ 0 → ∃ n : ℕ, 0 < n ∧
      (∀ t : ℝ, Z (t • d) - Z 0 = (n*π/|s|)^2*t^2/2) ∧
      (∀ y, ⟪d,G y⟫_ℝ = -((n*π/|s|)^2)*⟪d,y⟫_ℝ) := by
  have a := prepare r h₀ u hf line hv he
  refine ⟨a.nonzero,fun s hs sn => ?_⟩
  obtain ⟨n,hn,e⟩ := harmonic a.work a.zero a.even a.mono (abs_pos.mpr sn) (a.modulus s hs)
  refine ⟨n,hn,e,fun y => ?_⟩
  rw [a.project]
  have w : Well (component G d) (potential Z d) 1 := ⟨a.work,a.even,a.mono,one_pos⟩
  have g := w.potential ⟪d,y⟫_ℝ
  rw [funext e] at g
  have l := g.unique ((((hasDerivAt_id' ⟪d,y⟫_ℝ).pow 2).const_mul ((n*π/|s|)^2)).div_const 2)
  norm_num at l
  linarith

assert_kernel_only reversing_line

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
