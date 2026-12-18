import TetraStereo.ZakharovGlue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Positive weights for the support of a comparison

Count every occurrence on the left, keeping repetitions. The corresponding
barycentric average has trivial phase exactly on the integral rows.
-/

namespace Zakharov.Comparison
open Finset
open scoped Classical

variable {ι : Type}

theorem nontrivial_support (w : Comparison ι) : Nontrivial (Subtype w.imageSupport) := by
  obtain ⟨i,j,h⟩ := w.mixed
  exact ⟨⟨⟨w.left i,i,rfl⟩,⟨w.left j,j,rfl⟩,fun e => h (congrArg Subtype.val e)⟩⟩

private theorem phase_iff {x : ℂ} :
    Complex.exp (2 * Real.pi * Complex.I * x) = 1 ↔ ∃ n : ℤ, x = n := by
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Complex.exp_eq_one_iff]
  exact exists_congr fun n => by rw [mul_comm (n:ℂ), mul_right_inj' hp]

theorem phase_weights_iff [Fintype ι] (w : Comparison ι) :
    ∃ θ : Subtype w.imageSupport → ℝ, (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧
      ∀ r : ι → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (r i.val : ℂ)) = 1 ↔
        w.Integral r := by
  let p : Fin w.len → Subtype w.imageSupport := fun j => ⟨w.left j,j,rfl⟩
  let θ : Subtype w.imageSupport → ℝ := fun i =>
    ∑ j, if p j = i then (1:ℝ) / w.len else 0
  have hpos : 0 < w.len := by
    obtain ⟨i,_,_⟩ := w.mixed
    exact (Nat.zero_le _).trans_lt i.isLt
  have hl : (w.len:ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  refine ⟨θ,?_,?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := i.property
    have hp : p j = i := Subtype.ext hj
    exact sum_pos' (fun _ _ => by split <;> positivity)
      ⟨j, mem_univ j, by rw [if_pos hp]; positivity⟩
  · unfold θ
    rw [sum_comm]
    simp [hl]
  · intro r
    rw [phase_iff]
    have expand : ∑ i, θ i * (r i.val : ℝ) =
        (1:ℝ)/w.len * ∑ j, (r (w.left j) : ℝ) := by
      simp only [θ, sum_mul, ite_mul, zero_mul]
      rw [sum_comm, mul_sum]
      simp [p]
    apply exists_congr
    intro n
    rw [show (∑ i, (θ i : ℂ) * (r i.val : ℂ)) =
        ((∑ i, θ i * (r i.val : ℝ) : ℝ) : ℂ) by simp, ← Complex.ofReal_intCast,
        Complex.ofReal_inj, expand, mul_comm ((1:ℝ)/w.len), ← mul_div_assoc,
        mul_one, div_eq_iff hl, mul_comm (n:ℝ)]
    norm_cast

theorem phase_weights [Fintype ι] (w : Comparison ι) :
    ∃ θ : Subtype w.imageSupport → ℝ, (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧
      ∀ r : ι → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ∑ i, (θ i : ℂ) * (r i.val : ℂ)) = 1 →
        w.Integral r := by
  obtain ⟨θ,hp,hs,h⟩ := w.phase_weights_iff
  exact ⟨θ,hp,hs,fun r => (h r).mp⟩

assert_kernel_only phase_weights_iff

assert_kernel_only nontrivial_support
assert_kernel_only phase_weights
end Zakharov.Comparison
