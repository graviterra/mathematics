import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiResult
import TetraStereo.Engine.RingRotorRefRadialExtra

/-! # The signed Hessian matrix of the first unresolved force layer -/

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

/-- Degree index j corresponds to force degree 2j+3. -/
def entry (j : ℕ) (J : X →L[ℝ] Y) (x z : X) : ℝ :=
  (‖J x‖^2)^(j+1) * ‖J z‖^2 +
    (2 * ((j:ℝ)+1)) * (‖J x‖^2)^j * ⟪J x,J z⟫_ℝ^2

/-- Injectivity of the matrix with rows at ordered pairs of modes.
Allow all eigenvectors, so a single full rank eigenbasis suffices. -/
def RankAt (J : ι → X →L[ℝ] Y) (A : X →L[ℝ] X) (j : ℕ) : Prop :=
  ∀ c : ι → ℝ, (∀ (x z : X) (l w : ℝ), A x = l • x → A z = w • z →
    ∑ i, c i * entry j (J i) x z = 0) → ∀ i, c i = 0

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem entry_deriv (j : ℕ) (J : X →L[ℝ] Y) (x z : X) (c : ℝ) :
    HasDerivAt (fun t : ℝ =>
      c * (‖J (x+t • z)‖^2)^(j+1) * ⟪J z,J (x+t • z)⟫_ℝ)
      (c * entry j J x z) 0 := by
  have a : HasDerivAt (fun t : ℝ => J (x+t • z)) (J z) 0 := by
    simpa only [map_add,map_smul,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (J z)).const_add (J x)
  have b := (((a.inner ℝ a).pow (j+1)).const_mul c).mul
    ((hasDerivAt_const (0:ℝ) (J z)).inner ℝ a)
  simp only [Pi.pow_apply,zero_smul,add_zero,inner_zero_left,real_inner_self_eq_norm_sq,
    real_inner_comm (J z) (J x), Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one] at b
  convert b using 1
  unfold entry
  rw [real_inner_comm (J x) (J z)]
  ring

theorem delta_entry (he : Valid J I e) (hf : Valid J K f) (H P : X →L[ℝ] X)
    (j : ℕ) (x z : X) :
    ⟪z,fderiv ℝ (delta I e H K f P (j+1) 0) x z⟫_ℝ =
    ∑ i, coeff j * (mom I e i j - mom K f i j) * entry j (J i) x z := by
  have dx : HasDerivAt (fun t : ℝ => x+t • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have d := (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (((Position.scaled_differentiable (delta_smooth I e H K f P (j+1)) 0
       (x+(0:ℝ) • z)).hasFDerivAt).comp_hasDerivAt 0 dx)
  simp only [Function.comp_def,innerSL_apply_apply,zero_smul,add_zero,
    delta_read he hf,inner_sum,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right] at d
  apply d.unique
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    entry_deriv j (J i) x z (coeff j * (mom I e i j - mom K f i j)))

theorem delta_homogeneous (he : Valid J I e) (hf : Valid J K f) (H P : X →L[ℝ] X)
    (j : ℕ) (s : ℝ) (x : X) :
    delta I e H K f P (j+1) 0 (s • x) =
      s^(2*(j+1)+1) • delta I e H K f P (j+1) 0 x := by
  rw [delta_read he hf,delta_read he hf,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,smul_smul,
    pow_succ s, pow_mul]
  congr 1
  ring

assert_kernel_only entry_deriv
assert_kernel_only delta_entry
assert_kernel_only delta_homogeneous
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
