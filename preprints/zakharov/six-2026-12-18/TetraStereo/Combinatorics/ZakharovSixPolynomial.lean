import TetraStereo.Combinatorics.ZakharovSixDescent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Simultaneous open conditions on rational linear specializations

A rational linear retraction can preserve any prescribed finite set of
polynomial nonvanishing conditions on field elements. The projection need
not preserve multiplication.
-/

noncomputable section
namespace Zakharov.Six
open MvPolynomial
variable {K : Type*} [Field K] [CharZero K]

theorem avoidPolynomial (p : MvPolynomial K ℚ) (hp : aeval (id : K → K) p ≠ 0) :
    ∃ f : K →ₗ[ℚ] ℚ, f 1 = 1 ∧ eval f p ≠ 0 := by
  letI : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  let B := Module.Free.chooseBasis ℚ K
  let A := MvPolynomial (Module.Free.ChooseBasisIndex ℚ K) ℚ
  let U : K →ₗ[ℚ] A := B.constr ℚ (fun i => X i)
  let E : A →ₐ[ℚ] K := aeval B
  have eu : E.toLinearMap.comp U = LinearMap.id := by
    apply B.ext
    intro i
    simp [E, U]
    exact aeval_X _ _
  have hu (k : K) : E (U k) = k := DFunLike.congr_fun eu k
  obtain ⟨g, hg, _⟩ := avoidFinite (fun _ : Unit => (1 : K)) (fun _ => one_ne_zero)
  let F : K →ₗ[ℚ] A := U + g.smulRight (1 - U 1)
  have hF : F 1 = 1 := by simp [F, hg]
  have ef (k : K) : E (F k) = k := by simp [F, hu]
  have comp : E.comp (aeval F) = aeval (id : K → K) := by
    ext k
    simp [ef]
  have nz : aeval F p ≠ 0 := by
    intro h
    exact hp (by rw [← comp, AlgHom.comp_apply, h, map_zero])
  obtain ⟨x, hx⟩ := not_forall.mp (mt (MvPolynomial.funext (q := 0)) nz)
  let D : A →ₐ[ℚ] ℚ := aeval x
  let f := D.toLinearMap.comp F
  have comp' : D.comp (aeval F) = aeval f := by
    ext k
    simp [f]
  refine ⟨f, by simp [f, hF], ?_⟩
  intro h
  apply hx
  rw [map_zero]
  change D (aeval F p) = 0
  rw [← AlgHom.comp_apply, comp']
  exact h


/-- Preserve independence of two covectors while avoiding finitely many
exceptional values. -/
theorem avoidDet {S : Type*} [Finite S] {a b c d : K} (hd : a * d - b * c ≠ 0)
    (u : S → K) (hu : ∀ s, u s ≠ 0) :
    ∃ f : K →ₗ[ℚ] ℚ, f 1 = 1 ∧ f a * f d - f b * f c ≠ 0 ∧ ∀ s, f (u s) ≠ 0 := by
  letI := Fintype.ofFinite S
  let p : MvPolynomial K ℚ := (X a * X d - X b * X c) * ∏ s, X (u s)
  have hp : aeval (id : K → K) p ≠ 0 := by
    simp only [p, map_mul, map_sub, map_prod, aeval_X, id_eq]
    exact mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i _ => hu i)
  obtain ⟨f, hf, hr⟩ := avoidPolynomial p hp
  simp only [p, map_mul, map_sub, map_prod, eval_X, ne_eq, mul_eq_zero,
    not_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists] at hr
  exact ⟨f, hf, hr⟩


end Zakharov.Six
