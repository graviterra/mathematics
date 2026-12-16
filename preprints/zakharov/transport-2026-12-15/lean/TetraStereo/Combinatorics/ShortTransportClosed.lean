import TetraStereo.Combinatorics.ShortTransportSwitch
import TetraStereo.Combinatorics.ShortTransportFinite

/-!
# A single explicit characteristic for the exact lattice tests

Beyond the bound, the same size test over the algebraic closure of a
prime field is equivalent to the lattice test. The base field still
matters for the weak maximum.
-/
namespace Zakharov.Transport
open Short
variable {p m k : ℕ} [Fact p.Prime]

theorem from_closed (hp : height (depth k) < p) (hk : m*5 ≤ k)
    (h : feasible (AlgebraicClosure (ZMod p)) m) :
    feasible (AlgebraicClosure ℚ) m := by
  obtain ⟨T,X,hX⟩ := realization.mpr h
  obtain ⟨K,f,g,c,Y,tr⟩ := finite_descent X
  exact change_field (faithful_prime K hp) (faithful_zero _ _) hk
    (realization.mp ⟨T,Y,tr.fit T le_rfl id hX⟩)

theorem to_closed (hp : height (depth k) < p) (hk : m*5 ≤ k)
    (h : feasible (AlgebraicClosure ℚ) m) :
    feasible (AlgebraicClosure (ZMod p)) m := by
  obtain ⟨D,hD,X,hX⟩ := feasible_sheet.mp h
  obtain ⟨q,pr,hq,Y,hY⟩ := specialize_sheet hX (height (depth k))
  letI : Fact q.Prime := ⟨pr⟩
  exact change_field (faithful_prime (ZMod q) hq)
    (faithful_prime (AlgebraicClosure (ZMod p)) hp) hk
    (feasible_sheet.mpr ⟨D,hD,Y,hY⟩)

theorem closed_iff (hp : height (depth k) < p) (hk : m*5 ≤ k)
    (lo : 2 ≤ m) (hi : m ≤ 126) :
    feasible (AlgebraicClosure (ZMod p)) m ↔ m ≤ L 5 :=
  (Iff.intro (from_closed hp hk) (to_closed hp hk)).trans
    (obstruction_zero.symm.trans (obstruction_iff lo hi))

/-- The same characteristic bound controls every nonzero obstruction
integer without expanding the catalogue or its generators. -/
theorem prime_support (hk : m*5 ≤ k) (h : obstruction m ≠ 0) (hd : p ∣ obstruction m) :
    p ≤ height (depth k) := by
  by_contra! hp
  exact h (obstruction_zero.mpr (from_closed hp hk ((obstruction_prime h).mp hd)))

theorem test_43 (hp : height (depth 215) < p) :
    L 5 = 42 ↔ ¬ feasible (AlgebraicClosure (ZMod p)) 43 := by
  rw [closed_iff hp (by decide : 43*5 ≤ 215) (by decide) (by decide)]
  have := edel
  omega

theorem all_sizes (hp : height (depth 630) < p) (lo : 2 ≤ m) (hi : m ≤ 126) :
    feasible (AlgebraicClosure (ZMod p)) m ↔ m ≤ L 5 :=
  closed_iff hp (by omega) lo hi

assert_kernel_only from_closed
assert_kernel_only to_closed
assert_kernel_only closed_iff
assert_kernel_only prime_support
assert_kernel_only test_43
assert_kernel_only all_sizes
#print axioms Zakharov.Transport.closed_iff
#print axioms Zakharov.Transport.test_43
end Zakharov.Transport
