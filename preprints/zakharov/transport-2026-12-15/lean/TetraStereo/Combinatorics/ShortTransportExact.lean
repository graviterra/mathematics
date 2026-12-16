import TetraStereo.Combinatorics.ShortTransportBound
import TetraStereo.Combinatorics.ShortTransportField

/-!
# Exact finite field tests and the only remaining direction of failure

At the stated bound, compare the same normalized realization problem
over the base field and one finite extension. No size below or equal
to the weak maximum can witness a shortfall. It suffices to test the
very next size if it is at most 53.
-/
namespace Zakharov.Transport
open Short
variable {m p k r : ℕ} [Fact p.Prime]

theorem Normal.base_field (a : Normal m r) (h0 : 2^1048576 < p)
    (lo : 2 ≤ m) (hi : m ≤ 126) : restricted (ZMod p) m r ↔ m ≤ weak p 5 :=
  ⟨fun h => (finite_field_iff ((Last.power (by decide : 12074 ≤ 1048576)).trans_lt h0)
    lo hi).mpr h.feasible,a p h0⟩

theorem Normal.finite_field (a : Normal m r) (hp : threshold k < p)
    (hk : r ≤ k) (lo : 2 ≤ m) (hi : m ≤ 126) :
    restricted (extension p r) m r ↔ m ≤ L 5 :=
  finite_iff.trans (a.closed (parts hp).2 hk lo hi)

theorem Covers.gap (a : Covers k) (hp : threshold k < p) :
    weak p 5 < L 5 ↔ weak p 5 < 53 ∧
      restricted (extension p k) (weak p 5 + 1) k := by
  have h0 := (parts hp).1
  have lb : Link.base < weak p 5 + 1 := Nat.lt_succ_of_le (Last.five_lower h0)
  have lo : 2 ≤ weak p 5 + 1 := (show 2 ≤ 42 by decide).trans
    ((le_max_left 42 (2 * L 4)).trans lb.le)
  constructor
  · intro h
    have hi := (Last.down_gap h0 h).2.2.1
    have hs : weak p 5 + 1 ≤ 53 := Nat.succ_le_of_lt (h.trans_le hi)
    exact ⟨hs,((a _ lb hs).finite_field hp le_rfl lo (hs.trans (by decide))).mpr h⟩
  · rintro ⟨hs,h⟩
    have hi := Nat.succ_le_of_lt hs
    exact ((a _ lb hi).finite_field hp le_rfl lo (hi.trans (by decide))).mp h

theorem Covers.exact (a : Covers k) (hp : threshold k < p) :
    weak p 5 = L 5 ↔ (weak p 5 < 53 →
      ¬ restricted (extension p k) (weak p 5 + 1) k) := by
  rw [← not_and,← a.gap hp,not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm (a.upper Fact.out hp) h⟩

theorem single_test (hp : cutoff < p) :
    weak p 5 = L 5 ↔ (weak p 5 < 53 →
      ¬ restricted (extension p 135) (weak p 5 + 1) 135) :=
  cover_135.exact hp

theorem Covers.recover (a : Covers k) (hp : threshold k < p) :
    m ≤ L 5 ↔ m ≤ weak p 5 ∨ (weak p 5 < m ∧ m ≤ 53 ∧
      restricted (extension p k) m k) := by
  have h0 := (parts hp).1
  have low := Last.five_lower h0
  have test (hm : weak p 5 < m) (hi : m ≤ 53) :
      restricted (extension p k) m k ↔ m ≤ L 5 :=
    (a _ (low.trans_lt hm) hi).finite_field hp le_rfl
      ((show 2 ≤ 42 by decide).trans ((le_max_left _ _).trans (low.trans hm.le)))
      (hi.trans (by decide))
  constructor
  · intro h
    rcases le_or_gt m (weak p 5) with hd|hd
    · exact .inl hd
    have hi := h.trans (Last.down_gap h0 (hd.trans_le h)).2.2.1
    exact .inr ⟨hd,hi,(test hd hi).mpr h⟩
  · rintro (h|⟨hm,hi,h⟩)
    · exact h.trans (a.upper Fact.out hp)
    · exact (test hm hi).mp h

assert_kernel_only Normal.base_field
assert_kernel_only Normal.finite_field
assert_kernel_only Covers.gap
assert_kernel_only Covers.exact
assert_kernel_only Covers.recover
assert_kernel_only single_test
#print axioms Zakharov.Transport.Covers.gap
#print axioms Zakharov.Transport.single_test
#print axioms Zakharov.Transport.Covers.recover
end Zakharov.Transport
