import TetraStereo.Combinatorics.ShortTransportExact

/-!
# A prescribed finite field

Use the least prime strictly above the corresponding threshold, so no
external prime or unspecified extension degree occurs in the test.
The field is specified mathematically. Its size prevents direct enumeration.
-/
namespace Zakharov.Transport
open Short

private theorem next_exists (b : ℕ) : ∃ p, b < p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes (b+1)

def primeAt (r : ℕ) : ℕ := Nat.find (next_exists (threshold r))

theorem primeAt_spec (r : ℕ) : threshold r < primeAt r ∧ Nat.Prime (primeAt r) :=
  Nat.find_spec (next_exists (threshold r))

instance (r : ℕ) : Fact (Nat.Prime (primeAt r)) := ⟨(primeAt_spec r).2⟩

theorem primeAt_le {p r : ℕ} (hp : threshold r < p) (pr : Nat.Prime p) : primeAt r ≤ p :=
  Nat.find_min' (next_exists (threshold r)) ⟨hp,pr⟩

def test (m r : ℕ) : Prop := restricted (extension (primeAt r) r) m r

theorem Normal.test_iff {m r : ℕ} (a : Normal m r) (lo : 2 ≤ m) (hi : m ≤ 126) :
    test m r ↔ m ≤ L 5 :=
  a.finite_field (primeAt_spec r).1 le_rfl lo hi

theorem finite_coordinates (r : ℕ) :
    Nat.card (extension (primeAt r) r) = (primeAt r)^(period r) :=
  field_size _ _

assert_kernel_only primeAt_spec
assert_kernel_only primeAt_le
assert_kernel_only Normal.test_iff
assert_kernel_only finite_coordinates
#print axioms Zakharov.Transport.Normal.test_iff
end Zakharov.Transport
