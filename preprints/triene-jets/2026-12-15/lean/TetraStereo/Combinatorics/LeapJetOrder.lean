import TetraStereo.Combinatorics.LeapJetResidue
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Arbitrary-order congruences. Reduction of the chosen solution to a
lower order agrees with the chosen solution at that order. -/

variable {n k m b N M : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
variable {t : Script n m b} {D : Layout n k} {s : System n k} {v : Fin m → Row k}

abbrev Stage (I : Ideal R) (N : ℕ) := R ⧸ (I ^ N)

def reduction (I : Ideal R) (hN : 0 < N) : Stage I N →ₐ[ℚ] R ⧸ I :=
  Ideal.Quotient.factorₐ ℚ (Ideal.pow_le_self hN.ne')

def truncate (I : Ideal R) (h : M ≤ N) : Stage I N →ₐ[ℚ] Stage I M :=
  Ideal.Quotient.factorₐ ℚ (Ideal.pow_le_pow_right h)

theorem reduction_mk (I : Ideal R) (hN : 0 < N) (x : R) :
    reduction I hN (Ideal.Quotient.mk (I^N) x) = Ideal.Quotient.mk I x :=
  Ideal.Quotient.factor_mk (Ideal.pow_le_self hN.ne') x

theorem kernel_power (I : Ideal R) (hN : 0 < N) (x : Stage I N)
    (h : reduction I hN x = 0) : x ^ N = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [reduction_mk,Ideal.Quotient.eq_zero_iff_mem] at h
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow h N

theorem Correct.order (h : Correct t D s v) (I : Ideal R) (hN : 0 < N)
    (x : Fin n → Stage I N) (z : Fin m → Stage I N) :
    (reduction I hN ∘ x = 0 ∧ t.run x = z) ↔
      ∃! p, s.Equations p ∧ specialize (reduction I hN) p = origin (R ⧸ I) k ∧
        s.read p = x ∧ output v p = z :=
  h.lift_residue (reduction I hN) (fun y hy => ⟨N,kernel_power I hN y hy⟩) x z

theorem Correct.compatible (h : Correct t D s v) (I : Ideal R) (hN : 0 < N) (hMN : M ≤ N)
    (x : Fin n → Stage I N) (hx : reduction I hN ∘ x = 0) :
    let hnil : nilVec x := fun i => ⟨N,kernel_power I hN (x i) (congrFun hx i)⟩
    specialize (truncate I hMN) (h.regular.lift x hnil) =
      h.regular.lift (truncate I hMN ∘ x) (hnil.specialize (truncate I hMN)) :=
  h.regular.lift_natural _ _

/-- Ordinary one-parameter jets with coefficients in any commutative
rational algebra. At positive length N the representatives retain
coefficients of degrees 0 through N−1. -/
def parameter (R : Type) [CommRing R] : Ideal (Polynomial R) :=
  Ideal.span {Polynomial.X}

abbrev Truncated (R : Type) [CommRing R] (N : ℕ) := Stage (parameter R) N

omit [Algebra ℚ R] in
theorem parameter_pow (R : Type) [CommRing R] (N : ℕ) :
    (parameter R)^N = Ideal.span {Polynomial.X ^ N} :=
  Ideal.span_singleton_pow _ N

theorem reduction_constant (hN : 0 < N) (f : Polynomial R) :
    reduction (parameter R) hN (Ideal.Quotient.mk ((parameter R)^N) f) = 0 ↔
      f.coeff 0 = 0 := by
  rw [reduction_mk,Ideal.Quotient.eq_zero_iff_mem,parameter,Ideal.mem_span_singleton,
    Polynomial.X_dvd_iff]

theorem Correct.jet (h : Correct t D s v) (hN : 0 < N) (x : Fin n → Truncated R N)
    (z : Fin m → Truncated R N) :
    (reduction (parameter R) hN ∘ x = 0 ∧ t.run x = z) ↔
      ∃! p, s.Equations p ∧
        specialize (reduction (parameter R) hN) p = origin (Polynomial R ⧸ parameter R) k ∧
        s.read p = x ∧ output v p = z :=
  h.order (parameter R) hN x z

assert_kernel_only Correct.order
assert_kernel_only Correct.compatible
assert_kernel_only parameter_pow
assert_kernel_only reduction_constant
assert_kernel_only Correct.jet

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
