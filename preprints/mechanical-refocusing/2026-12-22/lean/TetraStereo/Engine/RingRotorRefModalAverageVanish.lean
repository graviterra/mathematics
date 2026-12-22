import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageLinear

/-! # Anisotropic vanishing at any common rest-to-rest time -/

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

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}
variable {F : X → X} {A : X →L[ℝ] X} {D : ℝ → X → X} {m : ℕ}
    {y v q b : ℝ → X} {x : X} {hc : Complete F}
variable [Fintype κ] {w : κ → ℝ} {z : κ → X} {S : κ → ℝ → ℝ}

theorem time_average (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f₀ : F 0 = 0) (ha : fderiv ℝ F 0 = A) (sym : A.toLinearMap.IsSymmetric)
    (hd : Continuous (Function.uncurry D))
    (he : ∀ s x, F (s • x) - A (s • x) = s^m • D s x)
    (rest : ∀ x, (hc.flow (x,0) h).2 = 0)
    (mode : ∀ i, A (z i) = w i • z i) (waves : Waves w S C) (a : κ → ℝ) :
    (∫ t in (0:ℝ)..h, ⟪mix z (fun i => C i t * a i),
      D 0 (mix z (fun i => C i t * a i))⟫_ℝ) = 0 := by
  have lin := mode_motion mode waves a
  have hv : ∑ i, (w i * S i 0 * a i) • z i = 0 := by simp [waves.start]
  obtain ⟨h₁,h₂⟩ := linear_rest hc af f₀ ha rest lin rfl hv
  exact leading_average hc af f₀ sym hd he rest lin hv h₁ h₂

variable [DecidableEq κ]

/-- The first candidate homogeneous potential term vanishes on each
family of mode directions with independent block reflection symmetry.
Partial commensurabilities, repeated frequencies and zero modes do not
require any resonance counting. -/
theorem vanish (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f₀ : F 0 = 0) (ha : fderiv ℝ F 0 = A) (sym : A.toLinearMap.IsSymmetric)
    (hd : Continuous (Function.uncurry D))
    (he : ∀ s x, F (s • x) - A (s • x) = s^m • D s x)
    (hh : 0 < h) (rest : ∀ x, (hc.flow (x,0) h).2 = 0)
    (mode : ∀ i, A (z i) = w i • z i)
    (radial : ∀ a, eval a p = ⟪mix z a,D 0 (mix z a)⟫_ℝ)
    (even : Invariant p) : p = 0 := by
  obtain ⟨S,C,waves⟩ := Waves.exists w
  apply even.zero hh waves.vel waves.velocity
  intro a
  simp_rw [radial]
  exact time_average hc af f₀ ha sym hd he rest mode waves a

assert_kernel_only time_average
assert_kernel_only vanish
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
