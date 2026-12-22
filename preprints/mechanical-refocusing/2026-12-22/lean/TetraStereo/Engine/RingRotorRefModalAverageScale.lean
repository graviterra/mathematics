import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageTaylor
import TetraStereo.Engine.RingRotorRefFourierLeading

/-! # Joint continuity of the scaled analytic remainder -/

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
open Fourier
variable {G B : X → X} {V : X → ℝ}

def errorPart (G B : X → X) (m : ℕ) (s : ℝ) (x : X) :=
  (s^m)⁻¹ • (G (s • x) - B (s • x))

omit [FiniteDimensional ℝ X] in
theorem error_cont (h : Leading G (m+1) B) :
    Continuous (Function.uncurry (errorPart G B (m+1))) := by
  let e := Function.uncurry (errorPart G B (m+1))
  have cs : Continuous (fun p : ℝ × X => p.1 • p.2) := continuous_fst.smul continuous_snd
  have ce : Continuous (fun p : ℝ × X => G (p.1 • p.2) - B (p.1 • p.2)) :=
    ((show ContDiff ℝ 1 G from h.orig.contDiff).continuous.comp cs).sub (h.smooth.continuous.comp cs)
  rw [continuous_iff_continuousAt]
  rintro ⟨s,x⟩
  by_cases hs : s = 0
  · subst s
    change Tendsto e (𝓝 (0,x)) (𝓝 (e (0,x)))
    rw [show e (0,x) = 0 by simp [e,errorPart],tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨K,hK⟩ := h.err.bound
    let g := fun p : ℝ × X => K * ‖p.1‖ * ‖p.2‖ ^ (m+1+1)
    have ct : Tendsto g (𝓝 (0,x)) (𝓝 0) := by
      have cg : Continuous g := by unfold g; fun_prop
      simpa [g] using cg.tendsto (0,x)
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ct
    have t : Tendsto (fun p : ℝ × X => p.1 • p.2) (𝓝 (0,x)) (𝓝 0) := by
      simpa using cs.tendsto (0,x)
    filter_upwards [t.eventually hK] with p hp
    rcases p with ⟨s,y⟩
    dsimp only at hp
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_smul,mul_pow] at hp
    change ‖(s^(m+1))⁻¹ • (G (s • y) - B (s • y))‖ ≤ K * ‖s‖ * ‖y‖ ^ (m+1+1)
    by_cases hz : s = 0
    · simp [hz]
    rw [norm_smul,norm_inv,norm_pow,inv_mul_le_iff₀ (by positivity)]
    exact hp.trans_eq (by ring)
  have ct : ContinuousAt (fun p : ℝ × X => (p.1^(m+1))⁻¹) (s,x) :=
    (continuous_fst.continuousAt.pow _).inv₀ (pow_ne_zero _ hs)
  exact ct.smul ce.continuousAt

omit [FiniteDimensional ℝ X] in
theorem scaled (h : Leading G (m+1) B) (g₀ : G 0 = 0) :
    ∃ D : ℝ → X → X, Continuous (Function.uncurry D) ∧ D 0 = B ∧
      ∀ s x, G (s • x) = s^(m+1) • D s x := by
  refine ⟨fun s x => B x + errorPart G B (m+1) s x,
    (h.smooth.continuous.comp continuous_snd).add (error_cont h),?_,?_⟩
  · funext x
    simp [errorPart]
  intro s x
  by_cases hs : s = 0
  · simp [hs,g₀]
  simp only [errorPart,smul_add,smul_inv_smul₀ (pow_ne_zero _ hs)]
  rw [← h.hom]
  abel

assert_kernel_only error_cont
assert_kernel_only scaled
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
