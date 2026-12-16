import TetraStereo.Combinatorics.ShortIdealInteger
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The exact prime support of an obstructed sheet

The integral constraints generate an ideal whose intersection with ℤ
has a single generator up to sign. When this generator is nonzero its
prime divisors are exactly the characteristics in which there is a
solution over an algebraic closure. Solvability over the prime field
itself is a stronger condition.
-/

namespace Zakharov.Short
open MvPolynomial Submodule.IsPrincipal
open scoped Classical

variable {L : Type}

/-- The integer generator is defined up to sign. -/
noncomputable def sheetObstruction (d : ℕ) (D : Sheet L) : ℤ :=
  generator ((sheetIdealZ d D).comap C)

theorem obstruction_mem (d : ℕ) (D : Sheet L) :
    C (sheetObstruction d D) ∈ sheetIdealZ d D :=
  generator_mem ((sheetIdealZ d D).comap C)

theorem obstruction_dvd_iff {d : ℕ} {D : Sheet L} {z : ℤ} :
    sheetObstruction d D ∣ z ↔ C z ∈ sheetIdealZ d D :=
  (mem_iff_generator_dvd ((sheetIdealZ d D).comap C)).symm

theorem obstruction_ne_zero (d : ℕ) (D : Sheet L) :
    sheetObstruction d D ≠ 0 ↔ 1 ∈ sheetIdeal d D := by
  rw [sheet_integer_iff]
  constructor
  · exact fun hn => ⟨_, hn, obstruction_mem d D⟩
  · rintro ⟨z, hz, hm⟩ h0
    exact hz (zero_dvd_iff.mp (h0 ▸ obstruction_dvd_iff.mpr hm : (0 : ℤ) ∣ z))

/-- If the reduced ideal contains one, then `1 = i + p q` with
`i` in the original ideal. Multiplication by the generator divided
by `p` puts that smaller integer in the original ideal as well. -/
private theorem reduced_proper {d p : ℕ} [Fact p.Prime] {D : Sheet L}
    (hn : sheetObstruction d D ≠ 0) (hp : (p : ℤ) ∣ sheetObstruction d D) :
    1 ∉ (sheetIdealZ d D).map (MvPolynomial.map (Int.castRingHom (ZMod p))) := by
  let f := Int.castRingHom (ZMod p)
  have surj := MvPolynomial.map_surjective (σ := SheetVar d D) f (ZMod.ringHom_surjective f)
  intro h1
  obtain ⟨i, hi, he⟩ := (Ideal.mem_map_iff_of_surjective _ surj).mp h1
  have hd : C (p : ℤ) ∣ 1 - i := by
    rw [C_dvd_iff_map_hom_eq_zero f _ (fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z p),
      map_sub, map_one, he, sub_self]
  obtain ⟨q, hq⟩ := hd
  obtain ⟨k, hk⟩ := hp
  have hm : C k ∈ sheetIdealZ d D := by
    have hsum : C k = C k * i + q * C (sheetObstruction d D) := by
      rw [hk, map_mul, show q * (C (p : ℤ) * C k) = C k * (C (p : ℤ) * q) by ring, ← hq]
      ring
    rw [hsum]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hi)
      (Ideal.mul_mem_left _ _ (obstruction_mem d D))
  obtain ⟨b, hb⟩ := obstruction_dvd_iff.mpr hm
  have hcancel : (1 : ℤ) = (p : ℤ) * b := by
    apply mul_left_cancel₀ hn
    rw [mul_one, mul_left_comm, ← hb]
    exact hk
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mpr ⟨b, hcancel⟩
  simp at hx

theorem obstruction_prime_iff [Fintype L] {d p : ℕ} [Fact p.Prime] {D : Sheet L}
    (hn : sheetObstruction d D ≠ 0) :
    (p : ℤ) ∣ sheetObstruction d D ↔
      ∃ Y : L → Fin d → AlgebraicClosure (ZMod p), matchesSheet Y D := by
  let K := AlgebraicClosure (ZMod p)
  constructor
  · intro hp
    let I := (sheetIdealZ d D).map (MvPolynomial.map (Int.castRingHom (ZMod p)))
    have hV : (zeroLocus K I).Nonempty := by
      by_contra hempty
      apply reduced_proper hn hp
      have hrad : (1 : MvPolynomial (SheetVar d D) (ZMod p)) ∈ I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
        exact fun v hv => (hempty ⟨v, hv⟩).elim
      obtain ⟨n, h⟩ := hrad
      simpa only [one_pow] using h
    obtain ⟨v, hv⟩ := hV
    refine ⟨fun i j => v (.inl (i, j)), ?_⟩
    intro R hR
    let r : ↥D := ⟨R, hR⟩
    refine ⟨v (.inr (r, none)), fun j => v (.inr (r, some j)), ?_⟩
    intro y hy
    let e : SheetEntry D := ⟨r, y, hy⟩
    have hentry : sheetEquationZ d D e ∈ sheetIdealZ d D :=
      Ideal.subset_span (Set.mem_range_self e)
    have he := hv _ (Ideal.mem_map_of_mem _ hentry)
    simp only [sheetEquationZ, map_sub, map_C, Int.coe_castRingHom, map_intCast,
      map_add, map_sum, map_mul, map_X, aeval_X, sub_eq_zero] at he
    exact he
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    apply (algebraMap (ZMod p) K).injective
    rw [map_intCast, map_zero]
    exact sheet_integer_vanishes (obstruction_mem d D) h

assert_kernel_only obstruction_mem
assert_kernel_only obstruction_dvd_iff
assert_kernel_only obstruction_ne_zero
assert_kernel_only obstruction_prime_iff
#print axioms Zakharov.Short.obstruction_prime_iff

end Zakharov.Short
