import TetraStereo.Combinatorics.UniversalPatchRat
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.ComputeDegree

/-! # Degree of a spherical candidate coordinate

Squaring the displacement from the line center removes the outer
radical. One more square leaves a linear expression in √(AB), whose
product with its conjugate is monic of degree eight. The certificate
can have repeated roots or factors of smaller degree.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open Polynomial
noncomputable section

private def octic (U V M N H : ℚ) : ℚ[X] :=
  let J := (X^2 + C M)^2 + C (N^2*H) - C (4*U) * X^2
  let K := C (2*N) * (X^2 + C M) - C (4*V) * X^2
  J^2 - C H * K^2

private theorem octic_degree (U V M N H : ℚ) :
    (octic U V M N H).Monic ∧ (octic U V M N H).natDegree = 8 := by
  have q : IsMonicOfDegree ((X : ℚ[X])^2 + C M) 2 :=
    (isMonicOfDegree_X_pow ℚ 2).add_right (by simp)
  have j : IsMonicOfDegree ((X^2 + C M)^2 + C (N^2*H) - C (4*U) * X^2) 4 :=
    ((q.pow 2).add_right (by rw [natDegree_C]; decide)).sub (by compute_degree!)
  have spec : IsMonicOfDegree (octic U V M N H) 8 :=
    (j.pow 2).sub (by compute_degree!)
  exact ⟨spec.monic, spec.natDegree_eq⟩

private theorem eliminate (x α d U V M N H : ℝ) (dh : d^2 = H)
    (ah : α^2 = U + V*d) (rel : x^2 + M + N*d = 2*x*α) :
    ((x^2 + M)^2 + N^2*H - 4*U*x^2)^2 - H*(2*N*(x^2 + M) - 4*V*x^2)^2 = 0 := by
  let J := (x^2 + M)^2 + N^2*H - 4*U*x^2
  let K := 2*N*(x^2 + M) - 4*V*x^2
  have r : J + K*d = 0 := by
    unfold J K
    linear_combination (x^2 + M + N*d + 2*x*α) * rel + 4*x^2 * ah - N^2 * dh
  change J^2 - H*K^2 = 0
  linear_combination (J - K*d) * r + K^2 * dh

/-- A rational polynomial certificate for a single coordinate. -/
def Root.certificate (z : Root) (i : Fin 3) : ℚ[X] :=
  let U := (z.u i)^2*z.A + (z.v i)^2*z.B
  let V := 2*z.u i*z.v i
  octic U V (U - (z.w i)^2*z.E) (V - (z.w i)^2*z.F) (z.A*z.B)

theorem Root.certificate_degree (z : Root) (i : Fin 3) :
    (z.certificate i).Monic ∧ (z.certificate i).natDegree = 8 :=
  octic_degree _ _ _ _ _

theorem Root.certificate_zero (z : Root) (ha : 0 ≤ z.A) (hb : 0 ≤ z.B)
    (h : 0 ≤ z.delta) (i : Fin 3) : aeval (z.point i) (z.certificate i) = 0 := by
  have A : (0 : ℝ) ≤ z.A := by exact_mod_cast ha
  have B : (0 : ℝ) ≤ z.B := by exact_mod_cast hb
  let α := Real.sqrt z.A * (z.u i : ℝ) + Real.sqrt z.B * (z.v i : ℝ)
  let d := Real.sqrt ((z.A : ℝ)*z.B)
  have dh : d^2 = (z.A:ℝ)*z.B := Real.sq_sqrt (mul_nonneg A B)
  have ah : α^2 = (z.u i : ℝ)^2*z.A + (z.v i : ℝ)^2*z.B + 2*z.u i*z.v i*d := by
    unfold α d
    rw [Real.sqrt_mul A]
    linear_combination (z.u i : ℝ)^2 * Real.sq_sqrt A + (z.v i : ℝ)^2 * Real.sq_sqrt B
  have dist : (z.point i - α)^2 = (z.w i : ℝ)^2 * ((z.E:ℝ) + z.F*d) := by
    have p : z.point i = α + Real.sqrt z.delta * (z.w i : ℝ) := rfl
    rw [p, add_sub_cancel_left, mul_pow, Real.sq_sqrt h, mul_comm]
    rfl
  simp only [certificate, octic, map_sub, map_mul, map_add, map_pow, aeval_C, aeval_X,
    map_ofNat]
  apply eliminate _ α d _ _ _ _ _ dh ah
  have cast (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  simp only [cast]
  linear_combination dist - ah

theorem degree (z : Root) (ha : 0 ≤ z.A) (hb : 0 ≤ z.B) (h : 0 ≤ z.delta) (i : Fin 3) :
    IsIntegral ℚ (z.point i) ∧ (minpoly ℚ (z.point i)).natDegree ≤ 8 := by
  obtain ⟨monic, deg⟩ := z.certificate_degree i
  have root := z.certificate_zero ha hb h i
  exact ⟨⟨_, monic, root⟩, (natDegree_le_natDegree (minpoly.min ℚ _ monic root)).trans_eq deg⟩

assert_kernel_only Root.certificate_degree
assert_kernel_only Root.certificate_zero
assert_kernel_only degree
end
end TetraStereo.Combinatorics.Universal.Patch
