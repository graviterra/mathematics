import TetraStereo.Combinatorics.ShortCatalogue
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz

/-!
# Rational ideal certificates for individual sheets

Every label has one point shared across the entire sheet. Each row
introduces one intercept and its own linear coefficients. Over an
algebraic closure the resulting system fails exactly when its ideal
over the rationals contains one.
-/

namespace Zakharov.Short
open MvPolynomial
open scoped Classical

variable {L : Type}

/-- Point coordinates on the left, row coefficients on the right.
The intercept is indexed by `none`. -/
abbrev SheetVar (d : ℕ) (D : Sheet L) :=
  (L × Fin d) ⊕ (↥D × Option (Fin d))

/-- One constraint for each prescribed entry of each row. -/
abbrev SheetEntry (D : Sheet L) := Σ R : ↥D, ↥R.val

noncomputable def sheetEquation (d : ℕ) (D : Sheet L) (e : SheetEntry D) :
    MvPolynomial (SheetVar d D) ℚ :=
  (e.2.val.2 : MvPolynomial (SheetVar d D) ℚ) -
    (X (.inr (e.1, none)) + ∑ j : Fin d, X (.inr (e.1, some j)) * X (.inl (e.2.val.1, j)))

noncomputable def sheetIdeal (d : ℕ) (D : Sheet L) : Ideal (MvPolynomial (SheetVar d D) ℚ) :=
  Ideal.span (Set.range (sheetEquation d D))

theorem sheet_zeroLocus (K : Type) [Field K] [Algebra ℚ K] (d : ℕ) (D : Sheet L) :
    (∃ Y : L → Fin d → K, matchesSheet Y D) ↔
    (zeroLocus K (sheetIdeal d D)).Nonempty := by
  rw [sheetIdeal, zeroLocus_span]
  constructor
  · rintro ⟨Y, hY⟩
    have h : ∀ R : ↥D, ∃ c : K, ∃ u : Fin d → K,
        ∀ y ∈ R.val, (y.2 : K) = c + ∑ j, u j * Y y.1 j :=
      fun R => hY R.val R.property
    choose c u hu using h
    let v : SheetVar d D → K
      | .inl (i, j) => Y i j
      | .inr (R, none) => c R
      | .inr (R, some j) => u R j
    refine ⟨v, ?_⟩
    rintro _ ⟨e, rfl⟩
    simp only [sheetEquation, map_sub, map_intCast, map_add, map_sum, map_mul, aeval_X,
      sub_eq_zero]
    exact hu e.1 e.2.val e.2.property
  · rintro ⟨v, hv⟩
    refine ⟨fun i j => v (.inl (i, j)), ?_⟩
    intro R hR
    let r : ↥D := ⟨R, hR⟩
    refine ⟨v (.inr (r, none)), fun j => v (.inr (r, some j)), ?_⟩
    intro y hy
    let e : SheetEntry D := ⟨r, y, hy⟩
    have he := hv (sheetEquation d D e) ⟨e, rfl⟩
    simp only [sheetEquation, map_sub, map_intCast, map_add, map_sum, map_mul, aeval_X,
      sub_eq_zero] at he
    exact he

theorem sheet_ideal [Fintype L] (d : ℕ) (D : Sheet L) :
    (∃ Y : L → Fin d → AlgebraicClosure ℚ, matchesSheet Y D) ↔ 1 ∉ sheetIdeal d D := by
  rw [sheet_zeroLocus]
  constructor
  · rintro ⟨v, hv⟩ h1
    exact one_ne_zero ((map_one (aeval (R := ℚ) v)).symm.trans (hv 1 h1))
  · intro h
    by_contra hempty
    apply h
    have hrad : (1 : MvPolynomial (SheetVar d D) ℚ) ∈ (sheetIdeal d D).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ)]
      exact fun v hv => (hempty ⟨v, hv⟩).elim
    obtain ⟨n, hn⟩ := hrad
    simpa using hn

assert_kernel_only sheet_zeroLocus
assert_kernel_only sheet_ideal
#print axioms Zakharov.Short.sheet_ideal

end Zakharov.Short
