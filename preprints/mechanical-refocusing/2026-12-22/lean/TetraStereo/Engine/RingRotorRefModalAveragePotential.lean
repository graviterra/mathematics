import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageVanish

/-! # Vanishing of the first nonlinear potential and force terms -/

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

variable {V : X → ℝ}

omit [FiniteDimensional ℝ X] in
theorem euler (hw : Work (D 0) V) (hom : ∀ (t : ℝ) x, V (t • x) = t^(m+1) * V x)
    (x : X) : ⟪x,D 0 x⟫_ℝ = -((m:ℝ)+1) * V x := by
  have b : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).smul_const x)
  have e := (hw _).comp_hasDerivAt 1 b
  simp only [Function.comp_def,hom,innerSL_apply_apply,one_smul,inner_neg_left] at e
  rw [real_inner_comm]
  have h := e.unique ((hasDerivAt_pow (m+1) (1:ℝ)).mul_const (V x))
  simp only [one_pow,Nat.cast_add,Nat.cast_one,mul_one] at h
  linarith

variable [DecidableEq κ]

/-- For a rest-to-rest duration, a homogeneous leading term admitting
a polynomial in block amplitudes and invariant under independent flips
vanishes identically. The linear frequencies need not be distinct. -/
theorem potential_zero (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f₀ : F 0 = 0) (ha : fderiv ℝ F 0 = A) (sym : A.toLinearMap.IsSymmetric)
    (hd : Continuous (Function.uncurry D))
    (he : ∀ s x, F (s • x) - A (s • x) = s^m • D s x)
    (hh : 0 < h) (rest : ∀ x, (hc.flow (x,0) h).2 = 0)
    (hw : Work (D 0) V) (hom : ∀ (t : ℝ) x, V (t • x) = t^(m+1) * V x)
    (blocks : X → κ → X) (sum : ∀ x, ∑ i, blocks x i = x)
    (mode : ∀ x i, A (blocks x i) = w i • blocks x i)
    (poly : ∀ x, ∃ p : MvPolynomial κ ℝ, ∀ a, eval a p = V (mix (blocks x) a))
    (flip : ∀ x i a, V (mix (blocks x) (fun j => sign i j * a j)) = V (mix (blocks x) a)) :
    V = 0 ∧ D 0 = 0 := by
  have hv : V = 0 := by
    funext x
    obtain ⟨p,hp⟩ := poly x
    have inv : Invariant p := by intro i a; rw [hp,hp,flip]
    obtain ⟨S,C,waves⟩ := Waves.exists w
    have hz : p = 0 := by
      apply inv.zero hh waves.vel waves.velocity
      intro a
      have e := time_average hc af f₀ ha sym hd he rest (mode x) waves a
      simp only [euler hw hom,intervalIntegral.integral_const_mul] at e
      simp_rw [hp]
      exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (by positivity))
    have e := hp (fun _ => 1)
    simpa [hz,mix,sum] using e.symm
  refine ⟨hv,?_⟩
  funext x
  have h := hw x
  rw [hv] at h
  have hz := h.unique (hasFDerivAt_const (0:ℝ) x)
  have heq := DFunLike.congr_fun hz (D 0 x)
  simpa [inner_neg_left,inner_self_eq_zero] using heq

assert_kernel_only euler
assert_kernel_only potential_zero
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
