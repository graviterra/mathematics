import Mathlib.Algebra.BigOperators.Associated
import TetraStereo.Combinatorics.ShortSpecialize
import TetraStereo.Combinatorics.ShortIdealSupport
import TetraStereo.Combinatorics.ShortHeight
import TetraStereo.Combinatorics.FiveStable

/-!
# One integer per size

Take a generator of the contraction to ℤ for each alternative and multiply
their absolute values. For sizes 2 through 126 the product vanishes exactly at the attainable sizes.
For a nonzero product, its prime divisors detect feasibility over algebraic
closures of prime fields. Rational descent is for the entire catalogue.
-/

namespace Zakharov.Short
open scoped Classical
open EmptySimplexPacking
variable {m p : ℕ}

/-- The choice of signs of the individual generators has no effect. -/
noncomputable def obstruction (m : ℕ) : ℕ :=
  ∏ D ∈ catalogue 126 5 (Fin m), (sheetObstruction 5 D).natAbs

theorem obstruction_zero :
    obstruction m = 0 ↔ feasible (AlgebraicClosure ℚ) m := by
  simp only [obstruction, Finset.prod_eq_zero_iff, Int.natAbs_eq_zero, feasible_ideal,
    ← obstruction_ne_zero, ne_eq, not_not]

/-- The input from the full geometric proof occurs here. -/
theorem obstruction_iff (lo : 2 ≤ m) (hi : m ≤ 126) :
    obstruction m = 0 ↔ m ≤ L 5 :=
  obstruction_zero.trans ((algebraic_iff stable_five lo hi).trans (lattice_iff lo hi).symm)

/-- Descent from K to ℚ may change the sheet and every coordinate. -/
theorem char_zero_iff (K : Type) [Field K] [Algebra ℚ K] (lo : 2 ≤ m) (hi : m ≤ 126) :
    feasible K m ↔ feasible ℚ m := by
  refine ⟨fun h => ?_,extend_field K⟩
  obtain ⟨D,hD,X,hX⟩ := feasible_sheet.mp h
  obtain ⟨v,hv⟩ := (sheet_zeroLocus K 5 D).mp ⟨X,hX⟩
  have hn : 1 ∉ sheetIdeal 5 D :=
    fun h1 => one_ne_zero ((map_one (MvPolynomial.aeval (R := ℚ) v)).symm.trans (hv 1 h1))
  exact (algebraic_iff (K := AlgebraicClosure ℚ) stable_five lo hi).mp
    (feasible_ideal.mpr ⟨D,hD,hn⟩)

theorem forty_two_obstruction : L 5 = 42 ↔ obstruction 43 ≠ 0 := by
  rw [ne_eq,obstruction_iff (by decide : 2 ≤ 43) (by decide)]
  have := edel
  omega

theorem forty_two_ideals :
    L 5 = 42 ↔ ∀ D ∈ catalogue 126 5 (Fin 43), 1 ∈ sheetIdeal 5 D := by
  rw [forty_two_obstruction,ne_eq,obstruction_zero,feasible_ideal]
  simp

theorem obstruction_prime [Fact p.Prime] (hn : obstruction m ≠ 0) :
    p ∣ obstruction m ↔ feasible (AlgebraicClosure (ZMod p)) m := by
  have hp := (Fact.out : p.Prime)
  rw [obstruction, hp.prime.dvd_finset_prod_iff, feasible_sheet]
  refine exists_congr fun D => and_congr_right fun hD => ?_
  have h : sheetObstruction 5 D ≠ 0 := by
    intro hz
    exact hn (Finset.prod_eq_zero hD (Int.natAbs_eq_zero.mpr hz))
  rw [← obstruction_prime_iff h]
  exact Int.natCast_dvd.symm

/-- The prime field solution is enough for necessity, even for zero product. -/
theorem prime_dvd [Fact p.Prime] (hp : 2^12074 < p)
    (lo : 2 ≤ m) (hi : m ≤ 126) (h : m ≤ weak p 5) : p ∣ obstruction m := by
  obtain ⟨D,hD,X,hX⟩ := feasible_sheet.mp ((finite_field_iff hp lo hi).mp h)
  have hz := sheet_prime_dvd (obstruction_mem 5 D) ⟨X,hX⟩
  exact dvd_trans (Int.natCast_dvd.mp hz)
    (Finset.dvd_prod_of_mem (fun R => (sheetObstruction 5 R).natAbs) hD)

/-- A lower witness and the obstruction at the very next size suffice.
The prime can be smaller than the obstruction if it does not divide it. -/
theorem exact_from_witness {H : ℕ} {X : Configuration (Fin m) 5}
    (hX : UnitConfig X) (lo : 42 ≤ m) (hi : m < 126)
    (hH : 1 ≤ H) (hc : ∀ i j, (X i j).natAbs ≤ H)
    [Fact p.Prime] (hp : 2^12074 < p) (hb : 720 * H^5 < p)
    (hn : ¬ p ∣ obstruction (m+1)) :
    L 5 = m ∧ weak p 5 = m := by
  have hlo : 2 ≤ m+1 := by omega
  have hl := (lSizes_iff (m := m) (d := 5)).mp ⟨X,hX⟩
  have hw := height_lower hX hH hc hb
  have h₁ : ¬ m+1 ≤ L 5 := fun h => hn (by rw [(obstruction_iff hlo hi).mpr h]; exact dvd_zero _)
  have h₂ : ¬ m+1 ≤ weak p 5 := fun h => hn (prime_dvd hp hlo hi h)
  omega

/-- If 42 is the answer, Edel supplies the lower inequality for every odd prime. -/
theorem forty_two_at_prime [Fact p.Prime] (hp : 2^12074 < p)
    (hn : ¬ p ∣ obstruction 43) : L 5 = 42 ∧ weak p 5 = 42 := by
  have h3 : 3 ≤ p := Nat.succ_le_of_lt <| lt_of_le_of_lt (by decide +kernel : 2 ≤ 2^12074) hp
  have h := (Edel.Modular.prime_bound (Fact.out : p.Prime)).mpr h3
  have h' : ¬ 43 ≤ weak p 5 := fun hw => hn (prime_dvd hp (by decide) (by decide) hw)
  exact ⟨forty_two_obstruction.mpr (fun e => hn (by rw [e]; exact dvd_zero _)), by omega⟩

assert_kernel_only obstruction_iff
assert_kernel_only char_zero_iff
assert_kernel_only forty_two_obstruction
assert_kernel_only forty_two_ideals
assert_kernel_only obstruction_prime
assert_kernel_only prime_dvd
assert_kernel_only exact_from_witness
assert_kernel_only forty_two_at_prime
#print axioms Zakharov.Short.char_zero_iff
#print axioms Zakharov.Short.forty_two_obstruction
#print axioms Zakharov.Short.obstruction_prime

end Zakharov.Short
