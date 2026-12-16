import TetraStereo.Combinatorics.ShortObstruction
import TetraStereo.Combinatorics.ShortFrobenius

/-!
# From candidate prime divisors to exact finite-field comparisons

A certificate at the first unattained size controls all possible upward
exceptions above the catalogue cutoff. An extremizer controls downward
exceptions. Frobenius equations test prime-field feasibility exactly.
-/

namespace Zakharov.Short
open scoped Classical
open EmptySimplexPacking
variable {m p : ℕ} [Fact p.Prime]

def properAt (p m : ℕ) : Prop :=
  ∃ D ∈ catalogue 126 5 (Fin m), 1 ∉ frobeniusIdeal 5 p D

theorem properAt_iff (hp : 2^12074 < p) (lo : 2 ≤ m) (hi : m ≤ 126) :
    properAt p m ↔ m ≤ weak p 5 := by
  rw [finite_field_iff hp lo hi, feasible_sheet]
  simp only [properAt, sheet_frobenius_iff]

/-- Divisibility is a necessary filter. The ideal with Frobenius equations
handles descent to the prime field itself, including the exceptional primes. -/
theorem upward_iff (hp : 2^12074 < p) (hi : L 5 < 126) :
    L 5 < weak p 5 ↔ p ∣ obstruction (L 5 + 1) ∧ properAt p (L 5 + 1) := by
  have h := edel
  have hlo : 2 ≤ L 5 + 1 := by omega
  rw [properAt_iff hp hlo hi]
  exact ⟨fun hw => ⟨prime_dvd hp hlo hi hw,hw⟩,fun hw => hw.2⟩

/-- A nonzero natural number controlling all possible upward jumps.
At the unconditional upper bound there is no larger size to test. -/
noncomputable def upperFactor : ℕ :=
  if L 5 < 126 then obstruction (L 5 + 1) else 1

theorem upperFactor_pos : 0 < upperFactor := by
  have h := edel
  unfold upperFactor
  split
  · rename_i hi
    exact Nat.pos_of_ne_zero (fun eq =>
      Nat.lt_irrefl _ ((obstruction_iff (by omega) hi).mp eq))
  · exact Nat.one_pos

theorem upward_dvd (hp : 2^12074 < p) (h : L 5 < weak p 5) : p ∣ upperFactor := by
  have hi := h.trans_le (MomentFive.weak_bound_five Fact.out)
  rw [upperFactor,if_pos hi]
  exact ((upward_iff hp hi).mp h).1

/-- This expression still requires the height of an extremizer and the
integer from the ideals at the next size. -/
noncomputable def threshold (H : ℕ) : ℕ :=
  max (max (2^12074) (720 * H^5)) upperFactor

theorem equality_outside {H : ℕ} {X : Configuration (Fin (L 5)) 5}
    (hX : UnitConfig X) (hH : 1 ≤ H) (hc : ∀ i j, (X i j).natAbs ≤ H)
    (hp : 2^12074 < p) (hb : 720 * H^5 < p) (hn : ¬ p ∣ upperFactor) :
    weak p 5 = L 5 :=
  le_antisymm (le_of_not_gt fun h => hn (upward_dvd hp h)) (height_lower hX hH hc hb)

theorem equality_above {H : ℕ} {X : Configuration (Fin (L 5)) 5}
    (hX : UnitConfig X) (hH : 1 ≤ H) (hc : ∀ i j, (X i j).natAbs ≤ H)
    (hp : threshold H < p) : weak p 5 = L 5 := by
  rw [threshold,max_lt_iff,max_lt_iff] at hp
  exact equality_outside hX hH hc hp.1.1 hp.1.2
    (fun hd => (not_le_of_gt hp.2) (Nat.le_of_dvd upperFactor_pos hd))

theorem exact_exception {H : ℕ} {X : Configuration (Fin (L 5)) 5}
    (hX : UnitConfig X) (hH : 1 ≤ H) (hc : ∀ i j, (X i j).natAbs ≤ H)
    (hp : 2^12074 < p) (hb : 720 * H^5 < p) :
    weak p 5 ≠ L 5 ↔ L 5 < 126 ∧ p ∣ upperFactor ∧ properAt p (L 5 + 1) := by
  have hlow := height_lower hX hH hc hb
  constructor
  · intro he
    have h := lt_of_le_of_ne hlow (Ne.symm he)
    have hi := h.trans_le (MomentFive.weak_bound_five Fact.out)
    exact ⟨hi,upward_dvd hp h,((upward_iff hp hi).mp h).2⟩
  · rintro ⟨hi,hd,h⟩
    rw [upperFactor,if_pos hi] at hd
    exact ((upward_iff hp hi).mpr ⟨hd,h⟩).ne'

assert_kernel_only properAt_iff
assert_kernel_only upperFactor_pos
assert_kernel_only upward_dvd
assert_kernel_only equality_outside
assert_kernel_only equality_above
assert_kernel_only exact_exception
#print axioms Zakharov.Short.equality_above
#print axioms Zakharov.Short.exact_exception

end Zakharov.Short
