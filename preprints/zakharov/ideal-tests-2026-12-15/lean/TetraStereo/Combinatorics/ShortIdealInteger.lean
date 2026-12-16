import TetraStereo.Combinatorics.ShortIdeal
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Obstructing a sheet by an integer

Pass from the rational unit ideal to an integer in the ideal of the
same equations over ℤ. Every prime allowing the sheet divides every
such integer. This statement is per sheet, with no size bound on the
integer certificate.
-/

namespace Zakharov.Short
open MvPolynomial
open scoped Classical

variable {L : Type}

noncomputable def sheetEquationZ (d : ℕ) (D : Sheet L) (e : SheetEntry D) :
    MvPolynomial (SheetVar d D) ℤ :=
  C e.2.val.2 -
    (X (.inr (e.1, none)) + ∑ j : Fin d, X (.inr (e.1, some j)) * X (.inl (e.2.val.1, j)))

noncomputable def sheetIdealZ (d : ℕ) (D : Sheet L) : Ideal (MvPolynomial (SheetVar d D) ℤ) :=
  Ideal.span (Set.range (sheetEquationZ d D))

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem sheetIdeal_map (d : ℕ) (D : Sheet L) :
    (sheetIdealZ d D).map (algebraMap (MvPolynomial (SheetVar d D) ℤ)
      (MvPolynomial (SheetVar d D) ℚ)) = sheetIdeal d D := by
  rw [sheetIdealZ, sheetIdeal, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext e
  simp [sheetEquationZ, sheetEquation]

/-- Clearing the denominators of a polynomial certificate for the unit ideal. -/
theorem sheet_integer_iff (d : ℕ) (D : Sheet L) :
    1 ∈ sheetIdeal d D ↔ ∃ z : ℤ, z ≠ 0 ∧ C z ∈ sheetIdealZ d D := by
  let M := (nonZeroDivisors ℤ).map (C (σ := SheetVar d D))
  rw [← sheetIdeal_map, ← map_one (algebraMap (MvPolynomial (SheetVar d D) ℤ)
      (MvPolynomial (SheetVar d D) ℚ)), IsLocalization.algebraMap_mem_map_algebraMap_iff M]
  simp only [mul_one]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hm⟩
    exact ⟨z, mem_nonZeroDivisors_iff_ne_zero.mp hz, hm⟩
  · rintro ⟨z, hz, hm⟩
    exact ⟨C z, ⟨z, mem_nonZeroDivisors_iff_ne_zero.mpr hz, rfl⟩, hm⟩

theorem sheet_integer_vanishes {K : Type} [Field K] {d : ℕ} {D : Sheet L} {z : ℤ}
    (hz : C z ∈ sheetIdealZ d D) (h : ∃ Y : L → Fin d → K, matchesSheet Y D) :
    (z : K) = 0 := by
  obtain ⟨Y, hY⟩ := h
  have hr : ∀ R : ↥D, ∃ c : K, ∃ u : Fin d → K,
      ∀ y ∈ R.val, (y.2 : K) = c + ∑ j, u j * Y y.1 j :=
    fun R => hY R.val R.property
  choose c u hu using hr
  let v : SheetVar d D → K
    | .inl (i, j) => Y i j
    | .inr (R, none) => c R
    | .inr (R, some j) => u R j
  have hv : sheetIdealZ d D ≤ RingHom.ker (aeval (R := ℤ) v) := by
    rw [sheetIdealZ, Ideal.span_le]
    rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [sheetEquationZ, map_sub, aeval_C, map_add, map_sum, map_mul, aeval_X,
      sub_eq_zero]
    exact hu e.1 e.2.val e.2.property
  simpa using RingHom.mem_ker.mp (hv hz)

theorem sheet_prime_dvd {d p : ℕ} [Fact p.Prime] {D : Sheet L} {z : ℤ}
    (hz : C z ∈ sheetIdealZ d D) (h : ∃ Y : L → Fin d → ZMod p, matchesSheet Y D) :
    (p : ℤ) ∣ z :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (sheet_integer_vanishes hz h)

assert_kernel_only sheet_integer_iff
assert_kernel_only sheet_integer_vanishes
assert_kernel_only sheet_prime_dvd
#print axioms Zakharov.Short.sheet_integer_iff
#print axioms Zakharov.Short.sheet_prime_dvd

end Zakharov.Short
