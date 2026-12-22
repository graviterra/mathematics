import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageEigenspaces

/-! # Global analytic anisotropic rigidity at a rest-to-rest time -/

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
variable [Fintype κ] {w : κ → ℝ}
variable [DecidableEq κ] {Z : X → κ → X}

omit [FiniteDimensional ℝ X] in
theorem Blocks.equilibrium (b : Blocks A V w Z) (ref : Reflections A V)
    (hw : Work F V) : F 0 = 0 := by
  have orth (x : X) : ⟪x,F 0⟫_ℝ = 0 := by
    nth_rw 1 [← b.resolve x]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e (s : ℝ) : V (s • -Z x i) = V (s • Z x i) := by
      have k := ref (w i) (s • Z x i) 0 (by rw [map_smul,b.eigen,smul_comm])
        (fun _ _ => inner_zero_left _)
      simpa using k
    have h := line_reflection hw _ _ e 0
    simp only [zero_smul,inner_neg_left] at h
    linarith
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (orth (F 0))

omit [FiniteDimensional ℝ X] in
theorem quadratic (hw : Work F V) (eq : F = ⇑A) (x : X) :
    V x = V 0 - ⟪A x,x⟫_ℝ / 2 := by
  let f := fun s : ℝ => V (s • x) + s^2 * ⟪A x,x⟫_ℝ / 2
  have d (s : ℝ) : HasDerivAt f 0 s := by
    have a : HasDerivAt (fun t : ℝ => t • x) x s := by
      simpa using (hasDerivAt_id' s).smul_const x
    have b := (hw _).comp_hasDerivAt s a
    convert b.add (((hasDerivAt_pow 2 s).mul_const ⟪A x,x⟫_ℝ).div_const 2) using 1
    simp only [innerSL_apply_apply,inner_neg_left,eq,map_smul,real_inner_smul_left]
    norm_num
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) 1 0
  simp [f] at e
  linarith

/-- No common period or linearization is postulated. One positive
duration returning all stationary launches to rest suffices. -/
theorem analytic_rigidity (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F V) (ref : Reflections (fderiv ℝ F 0) V)
    (hh : 0 < h) (rest : ∀ x, (hc.flow (x,0) h).2 = 0) :
    F = ⇑(fderiv ℝ F 0) ∧ ∀ x, V x = V 0 - ⟪fderiv ℝ F 0 x,x⟫_ℝ / 2 := by
  obtain ⟨ι,fi,di,μ,Y,b⟩ := spectral_blocks (derivative_symmetric hw af.contDiff rfl) ref
  have eq := b.rigid hc af hw (b.equilibrium ref hw) rfl hh rest
  exact ⟨eq,quadratic hw eq⟩

assert_kernel_only Blocks.equilibrium
assert_kernel_only quadratic
assert_kernel_only analytic_rigidity
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
