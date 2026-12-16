import TetraStereo.Combinatorics.ShortLastGap
import TetraStereo.Combinatorics.ShortPrimeIdeal

/-!
# Eleven remaining sizes

The comparison outside the interval is independent of the ideal tests.
Inside, the previous ideal and prime-field tests are exact. Combining
the two gives a single finite set of candidate primes for upward jumps
that does not take L(5) as an input.
-/
namespace Zakharov.Last
open Short Finset
variable {p m : ℕ}

noncomputable def elevenFactor : ℕ :=
  ∏ j ∈ Icc 43 53, if obstruction j = 0 then 1 else obstruction j

theorem eleven_pos : 0 < elevenFactor := by
  apply prod_pos
  intro j _
  split
  · exact Nat.one_pos
  · exact Nat.pos_of_ne_zero (by assumption)

variable [Fact p.Prime]

omit [Fact p.Prime] in
theorem old_cut (hp : 2^1048576 < p) : 2^12074 < p :=
  (power (by decide : 12074 ≤ 1048576)).trans_lt hp

theorem eleven (hp : 2^1048576 < p) :
    weak p 5 = L 5 ↔ ∀ m ∈ Icc 43 53, (properAt p m ↔ obstruction m = 0) := by
  have tests (m : ℕ) (hm : m ∈ Icc 43 53) :
      (properAt p m ↔ obstruction m = 0) ↔ (m ≤ weak p 5 ↔ m ≤ L 5) := by
    have h := mem_Icc.mp hm
    rw [properAt_iff (old_cut hp) (by omega) (by omega),obstruction_iff (by omega) (by omega)]
  constructor
  · intro he m hm
    exact (tests m hm).mpr (by rw [he])
  intro h
  have all (m : ℕ) : m ≤ weak p 5 ↔ m ≤ L 5 := by
    by_cases hm : m ∈ Icc 43 53
    · exact (tests m hm).mp (h m hm)
    rw [← wSizes_iff Fact.out,← lSizes_iff]
    rw [mem_Icc] at hm
    exact outside hp (by omega)
  exact le_antisymm ((all _).mp le_rfl) ((all _).mpr le_rfl)

/-- Each size strictly above the lattice maximum and below or equal to
the modular maximum supplies a nonzero integer divisible by p. -/
theorem upward_each (hp : 2^1048576 < p) (h : L 5 < m) (hm : m ≤ weak p 5) :
    m ∈ Icc 43 53 ∧ obstruction m ≠ 0 ∧ p ∣ obstruction m := by
  have hi := (up_gap hp (h.trans_le hm)).2.2.1
  have lo := edel
  exact ⟨mem_Icc.mpr (by omega),fun he => h.not_ge
    ((obstruction_iff (by omega) (by omega)).mp he),prime_dvd (old_cut hp) (by omega) (by omega) hm⟩

theorem eleven_dvd (hp : 2^1048576 < p) (h : L 5 < weak p 5) : p ∣ elevenFactor := by
  obtain ⟨hm,ne,dvd⟩ := upward_each hp h le_rfl
  unfold elevenFactor
  rw [(Fact.out : p.Prime).prime.dvd_finset_prod_iff]
  exact ⟨_,hm,by rw [if_neg ne]; exact dvd⟩

/-- At the upper side the remaining bound is specified by eleven
integers. No extremizer or unknown maximum occurs in the bound. -/
theorem upper (hp : 2^1048576 < p) (h : elevenFactor < p) : weak p 5 ≤ L 5 :=
  le_of_not_gt fun he => h.not_ge (Nat.le_of_dvd eleven_pos (eleven_dvd hp he))

/-- An exact formula for the maximum from one prime and the eleven
characteristic-zero tests. No ideal at a larger size is needed. -/
theorem lattice_test (hp : 2^1048576 < p) (m : ℕ) :
    m ≤ L 5 ↔ if m ∈ Icc 43 53 then obstruction m = 0 else m ≤ weak p 5 := by
  split
  · rename_i hm
    rw [mem_Icc] at hm
    exact (obstruction_iff (by omega) (by omega)).symm
  · rename_i hm
    rw [mem_Icc] at hm
    rw [← lSizes_iff,← wSizes_iff Fact.out]
    exact (outside hp (by omega)).symm

assert_kernel_only eleven_pos
assert_kernel_only eleven
assert_kernel_only upward_each
assert_kernel_only eleven_dvd
assert_kernel_only upper
assert_kernel_only lattice_test
#print axioms Zakharov.Last.eleven
#print axioms Zakharov.Last.lattice_test
end Zakharov.Last
