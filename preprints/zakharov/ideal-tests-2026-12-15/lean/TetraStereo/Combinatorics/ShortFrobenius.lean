import TetraStereo.Combinatorics.ShortIdealSupport
import Mathlib.FieldTheory.Finite.Basic

/-!
# An exact test over the prime field

Adjoin the characteristic and one Frobenius equation per variable to
the integral ideal. In a residue field of any maximal ideal containing
these relations, the images of all variables lie in the prime subfield.
This gives an exact test even if the original integer obstruction is zero.
-/

namespace Zakharov.Short
open MvPolynomial
open scoped Classical

variable {L : Type}

noncomputable def frobeniusIdeal (d p : ℕ) (D : Sheet L) :
    Ideal (MvPolynomial (SheetVar d D) ℤ) :=
  sheetIdealZ d D ⊔ Ideal.span (insert (C (p : ℤ)) (Set.range fun i => X i ^ p - X i))

theorem frobenius_char (d p : ℕ) (D : Sheet L) : C (p : ℤ) ∈ frobeniusIdeal d p D :=
  Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))

private theorem frobenius_vanishes {d p : ℕ} [Fact p.Prime] {D : Sheet L}
    (h : ∃ Y : L → Fin d → ZMod p, matchesSheet Y D) :
    ∃ v : SheetVar d D → ZMod p, frobeniusIdeal d p D ≤ RingHom.ker (aeval (R := ℤ) v) := by
  obtain ⟨Y, hY⟩ := h
  have hr : ∀ R : ↥D, ∃ c : ZMod p, ∃ u : Fin d → ZMod p,
      ∀ y ∈ R.val, (y.2 : ZMod p) = c + ∑ j, u j * Y y.1 j :=
    fun R => hY R.val R.property
  choose c u hu using hr
  let v : SheetVar d D → ZMod p
    | .inl (i, j) => Y i j
    | .inr (R, none) => c R
    | .inr (R, some j) => u R j
  refine ⟨v, sup_le ?_ ?_⟩
  · rw [sheetIdealZ, Ideal.span_le]
    rintro _ ⟨e, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [sheetEquationZ, map_sub, aeval_C, map_add, map_sum, map_mul, aeval_X,
      sub_eq_zero]
    exact hu e.1 e.2.val e.2.property
  · rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · simp [RingHom.mem_ker]
    · simp [RingHom.mem_ker, ZMod.pow_card]

theorem sheet_frobenius_iff (d p : ℕ) [Fact p.Prime] (D : Sheet L) :
    (∃ Y : L → Fin d → ZMod p, matchesSheet Y D) ↔ 1 ∉ frobeniusIdeal d p D := by
  constructor
  · intro h h1
    obtain ⟨v, hv⟩ := frobenius_vanishes h
    have he := RingHom.mem_ker.mp (hv h1)
    exact one_ne_zero ((map_one _).symm.trans he)
  · intro hn
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (by simpa only [ne_eq, Ideal.eq_top_iff_one] using hn : frobeniusIdeal d p D ≠ ⊤)
    let K := MvPolynomial (SheetVar d D) ℤ ⧸ M
    letI : Field K := Ideal.Quotient.field M
    let f : MvPolynomial (SheetVar d D) ℤ →+* K := Ideal.Quotient.mk M
    have kill : ∀ a ∈ frobeniusIdeal d p D, f a = 0 :=
      fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
    letI : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      have hp := kill _ (frobenius_char d p D)
      simpa using hp)
    let g := ZMod.castHom (m := p) dvd_rfl K
    have fixed : ∀ i : SheetVar d D, ∃ a : ZMod p, g a = f (X i) := by
      intro i
      have hi : X i ^ p - X i ∈ frobeniusIdeal d p D :=
        Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      have hpow := kill _ hi
      rw [map_sub, map_pow, sub_eq_zero] at hpow
      have hbot := (Subfield.mem_bot_iff_pow_eq_self K p).mpr hpow
      obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p K).mp hbot
      exact ⟨z, (map_intCast g z).trans hz⟩
    choose v hv using fixed
    refine ⟨fun i j => v (.inl (i, j)), ?_⟩
    intro R hR
    let r : ↥D := ⟨R, hR⟩
    refine ⟨v (.inr (r, none)), fun j => v (.inr (r, some j)), ?_⟩
    intro y hy
    let e : SheetEntry D := ⟨r, y, hy⟩
    have he : sheetEquationZ d D e ∈ sheetIdealZ d D :=
      Ideal.subset_span (Set.mem_range_self e)
    have hval := kill _ (Ideal.mem_sup_left he)
    have hc (a : ℤ) : C a = (a : MvPolynomial (SheetVar d D) ℤ) := by
      exact map_intCast (C : ℤ →+* MvPolynomial (SheetVar d D) ℤ) a
    simp only [sheetEquationZ, map_sub, map_add, map_sum, map_mul, sub_eq_zero,
      hc, map_intCast] at hval
    apply g.injective
    simp only [map_intCast, map_add, map_sum, map_mul, hv]
    exact hval

theorem frobenius_integer_iff {d p : ℕ} [Fact p.Prime] {D : Sheet L} {z : ℤ}
    (h : ∃ Y : L → Fin d → ZMod p, matchesSheet Y D) :
    C z ∈ frobeniusIdeal d p D ↔ (p : ℤ) ∣ z := by
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := frobenius_vanishes h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa using RingHom.mem_ker.mp (hv hz)
  · rintro ⟨b, rfl⟩
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (frobenius_char d p D)

assert_kernel_only sheet_frobenius_iff
assert_kernel_only frobenius_integer_iff
#print axioms Zakharov.Short.sheet_frobenius_iff

end Zakharov.Short
