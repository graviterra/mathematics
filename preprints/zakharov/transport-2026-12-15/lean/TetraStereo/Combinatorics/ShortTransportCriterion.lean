import TetraStereo.Combinatorics.ShortTransportDecision
import TetraStereo.Combinatorics.ShortTransportTwins

/-!
# Local and global prime-valued readings

In one fixed finite field, the size tests have the same domain.
Even large configurations can pass the local condition and fail
the global one, while a different configuration at the very same
size satisfies the global condition.
-/
namespace Zakharov.Transport
open Short
variable {p r m : ℕ} [Fact p.Prime]

theorem finite_separation (hr : 0 < r) (p : ℕ) [Fact p.Prime] :
    (∃ X : Fin (2 * weak p 4) → Fin 5 → extension p r, Readout p X ∧ ¬ Global p X) ∧
    (∃ Y : Fin (2 * weak p 4) → Fin 5 → extension p r, Global p Y) := by
  refine ⟨?_,(global_max _).mpr (double_weak 4)⟩
  have h₂ : 1 < period r := one_lt_pow₀
    (show 1 < factor (2^(depth r)) by
      have := Nat.factorial_pos (2^(depth r))
      unfold factor
      omega) hr.ne'
  have big : p < Nat.card (extension p r) := by
    rw [field_size]
    exact (pow_one p).symm.trans_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt h₂)
  have fail : ¬ Function.Surjective (algebraMap (ZMod p) (extension p r)) := by
    intro surj
    have small := Nat.card_le_card_of_surjective _ surj
    rw [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at small
    exact big.not_ge small
  unfold Function.Surjective at fail
  push_neg at fail
  obtain ⟨α,hα⟩ := fail
  exact twins_gap (α := α) (fun ⟨a,e⟩ => hα a e)

theorem fixed_field (lo : 2 ≤ m) (hi : m ≤ 126) :
    ((∃ X : Fin m → Fin 5 → extension (primeAt 630) 630,
        Readout (primeAt 630) X) ↔ m ≤ L 5) ∧
    ((∃ X : Fin m → Fin 5 → extension (primeAt 630) 630,
        Global (primeAt 630) X) ↔ m ≤ weak (primeAt 630) 5) :=
  unrestricted_comparison (primeAt_spec _).1 lo hi

omit [Fact p.Prime] in
theorem prime_ceiling (pr : p.Prime) (hp : threshold 106 < p) :
    weak p 5 ≤ Geometric.polytopeMax 5 := by
  rw [Geometric.polytopeMax_eq]
  exact upper_106 pr hp

theorem polytope_42 :
    Geometric.polytopeMax 5 = 42 ↔ ¬ LocalTest (primeAt 89) 43 89 := by
  rw [Geometric.polytopeMax_eq]
  exact single_field

theorem next_size_test (hp : threshold 106 < p) :
    weak p 5 = L 5 ↔ (weak p 5 < 53 → ¬ LocalTest p (weak p 5 + 1) 106) := by
  rw [← not_and,← local_shortfall hp,not_lt]
  exact ⟨fun e => e.ge,fun h => le_antisymm (upper_106 Fact.out hp) h⟩

assert_kernel_only finite_separation
assert_kernel_only fixed_field
assert_kernel_only prime_ceiling
assert_kernel_only polytope_42
assert_kernel_only next_size_test
#print axioms Zakharov.Transport.finite_separation
#print axioms Zakharov.Transport.fixed_field
#print axioms Zakharov.Transport.prime_ceiling
#print axioms Zakharov.Transport.polytope_42
#print axioms Zakharov.Transport.next_size_test
end Zakharov.Transport
