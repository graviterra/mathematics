import TetraStereo.Combinatorics.ShortTransportPrime
import TetraStereo.Combinatorics.ShortTransportDouble
import TetraStereo.Combinatorics.ShortTransportChartSide
import TetraStereo.Combinatorics.ShortParityCubeUnit
import TetraStereo.Combinatorics.ShortParityCubeTernary

/-!
# The finite test at 43 and a uniform numerical upper cutoff

The 43-point question requires at most 89 free entries and no input
from the unknown value in dimension four. For all possible upward
exceptions, 106 entries suffice. The finite tests are specified, not
evaluated. The zero-sum problem itself is over the prime field.
-/
namespace Zakharov.Transport
open Short
variable {p m n k : ℕ}

theorem budget (lo : 43 ≤ m) (hi : m ≤ 126) (h₂ : 2*m ≤ k)
    (h₅ : 5*m + 52 ≤ 3*k) : Normal m k := by
  by_cases h : m ≤ 2 * L 4
  · exact normal_double lo hi h (by omega)
  have lb : Link.base < m := by unfold Link.base; omega
  intro q _ hq hw
  obtain ⟨X,hx,u,hu⟩ := normalized_budget hq lb hw h₂ h₅
  exact of_hollow (u := u) hq (by omega) hi hx hu

theorem normal_43 : Normal 43 89 :=
  budget le_rfl (by decide) (by decide) (by decide)

theorem forty_two : L 5 = 42 ↔ ¬ test 43 89 := by
  rw [normal_43.test_iff (by decide) (by decide)]
  have := edel
  omega

theorem finite_43 [Fact p.Prime] (hp : threshold 89 < p) :
    L 5 = 42 ↔ ¬ restricted (extension p 89) 43 89 := by
  rw [normal_43.finite_field hp le_rfl (by decide) (by decide)]
  have := edel
  omega

theorem exact_42 (h : L 5 = 42) (hn : 1 < n) (ho : Odd n)
    (pr : p.Prime) (hd : p ∣ n) (hp : threshold 89 < p) : weak n 5 = 42 := by
  letI : Fact p.Prime := ⟨pr⟩
  obtain ⟨h0,ht⟩ := parts hp
  refine le_antisymm ((Link.weak_divisor (Nat.zero_lt_of_lt hn) pr hd).trans ?_)
    ((Link.five_odd hn).mpr ho)
  by_contra! bad
  have hw : 43 ≤ weak p 5 := bad
  have le := normal_43.upper ht h0 le_rfl (by decide) (by decide) hw
  exact absurd (h ▸ le : 43 ≤ 42) (by decide)

theorem cover_106 : Covers 106 := by
  intro m lb hi
  have lo : 42 < m := lt_of_le_of_lt (le_max_left _ _) lb
  exact budget lo (by omega) (by omega) (by omega)

theorem upper_106 (pr : p.Prime) (hp : threshold 106 < p) : weak p 5 ≤ L 5 :=
  cover_106.upper pr hp

theorem factor_106 (hn : 0 < n) (pr : p.Prime) (hd : p ∣ n) (hp : threshold 106 < p) :
    weak n 5 ≤ L 5 := (Link.weak_divisor hn pr hd).trans (upper_106 pr hp)

theorem exact_106 [Fact p.Prime] (hp : threshold 106 < p) :
    weak p 5 = L 5 ↔ (weak p 5 < 53 →
      ¬ restricted (extension p 106) (weak p 5 + 1) 106) :=
  cover_106.exact hp

theorem shortfall [Fact p.Prime] (hp : threshold 106 < p) :
    weak p 5 < L 5 ↔ weak p 5 < 53 ∧
      restricted (extension p 106) (weak p 5 + 1) 106 :=
  cover_106.gap hp

theorem recover [Fact p.Prime] (hp : threshold 106 < p) :
    m ≤ L 5 ↔ m ≤ weak p 5 ∨ (weak p 5 < m ∧ m ≤ 53 ∧
      restricted (extension p 106) m 106) :=
  cover_106.recover hp

theorem window_test (lo : 43 ≤ m) (hi : m ≤ 53) : test m 106 ↔ m ≤ L 5 :=
  (budget lo (by omega) (by omega) (by omega : 5*m + 52 ≤ 3*106)).test_iff (by omega) (by omega)

theorem full_test (lo : 43 ≤ m) (hi : m ≤ 126) : test m 252 ↔ m ≤ L 5 :=
  (budget lo hi (by omega) (by omega : 5*m + 52 ≤ 3*252)).test_iff (by omega) hi

assert_kernel_only budget
assert_kernel_only normal_43
assert_kernel_only forty_two
assert_kernel_only finite_43
assert_kernel_only exact_42
assert_kernel_only cover_106
assert_kernel_only upper_106
assert_kernel_only factor_106
assert_kernel_only exact_106
assert_kernel_only shortfall
assert_kernel_only recover
assert_kernel_only window_test
assert_kernel_only full_test
#print axioms Zakharov.Transport.forty_two
#print axioms Zakharov.Transport.upper_106
#print axioms Zakharov.Transport.exact_106
#print axioms Zakharov.Transport.full_test
end Zakharov.Transport
