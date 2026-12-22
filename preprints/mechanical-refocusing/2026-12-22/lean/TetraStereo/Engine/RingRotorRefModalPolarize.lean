import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Vandermonde
import TetraStereo.Engine.RingRotorRefModalTest

/-! # Reading two occurrences of any chosen mode by univariate interpolation -/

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

theorem polynomial_zero {n : ℕ} (c : ℕ → ℝ)
    (h : ∀ s : ℝ, (∑ j ∈ Finset.range n, s^j * c j) = 0) (j : ℕ) (hj : j < n) :
    c j = 0 := by
  let a := fun i : Fin n => ((i:ℕ):ℝ)
  have ha : Function.Injective a := by
    intro i k e
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) e
  have z := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (v := fun i : Fin n => c i) ha (by
      intro i
      exact (Fin.sum_univ_eq_sum_range (fun k => a i ^ k * c k) n).trans (h _))
  exact congrFun z ⟨j,hj⟩

variable {W : ℝ → ℝ} {u v : ι → ℝ → ℝ} {c : ι → ℝ}

/-- Extract the quadratic coefficient of a scalar family of integrated powers. -/
theorem polarize (n : ℕ) (h : ℝ) (cw : Continuous W)
    (cu : ∀ i, Continuous (u i)) (cv : ∀ i, Continuous (v i))
    (hz : ∀ s : ℝ, (∫ t in (0:ℝ)..h, W t *
      ∑ i, c i * (u i t + s * v i t)^(n+2)) = 0) :
    (∫ t in (0:ℝ)..h, W t * ∑ i, c i * (v i t)^2 * (u i t)^n) = 0 := by
  let g := fun j : ℕ => fun t =>
    W t * ∑ i, c i * (v i t)^j * (u i t)^(n+2-j)
  have cg (j : ℕ) : Continuous (g j) := by unfold g; fun_prop
  let r := fun j => ((n+2).choose j : ℝ) * ∫ t in (0:ℝ)..h, g j t
  have hp (s : ℝ) : (∑ j ∈ Finset.range (n+2+1), s^j * r j) = 0 := by
    have eq (t : ℝ) : W t * (∑ i, c i * (u i t + s * v i t)^(n+2)) =
        ∑ j ∈ Finset.range (n+2+1), s^j * (((n+2).choose j : ℝ) * g j t) := by
      simp only [add_comm (u _ t),add_pow,Finset.mul_sum,g]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      ring
    have hs := hz s
    simp_rw [eq] at hs
    rw [intervalIntegral.integral_finset_sum
      (f := fun j t => s^j * (((n+2).choose j : ℝ) * g j t)) (fun j _ =>
      (continuous_const.mul (continuous_const.mul (cg j))).intervalIntegrable _ _)] at hs
    simpa only [intervalIntegral.integral_const_mul,r] using hs
  have z := polynomial_zero r hp 2 (by omega)
  have pc : (0:ℝ) < ((n+2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+2)
  simpa only [g,Nat.add_sub_cancel] using (mul_eq_zero.mp z).resolve_left pc.ne'

/-- The degree-four rank test, indexed by ordered pairs of scalar modes. -/
def FourthRank {κ : Type} (d : κ → ι → ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ a b, ∑ i, c i * (d b i)^2 * (d a i)^2 = 0) → ∀ i, c i = 0

assert_kernel_only polynomial_zero
assert_kernel_only polarize
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
