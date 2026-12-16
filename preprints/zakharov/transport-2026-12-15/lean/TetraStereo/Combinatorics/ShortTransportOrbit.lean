import TetraStereo.Combinatorics.ShortTransportPair
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.GroupTheory.OrderOfElement

/-!
# A common Frobenius period for roots

An iterate fixing all coefficients permutes the distinct roots already
in the ambient field. Their number is at most the degree, so the order
of this permutation divides the factorial of any degree bound.
-/
namespace Zakharov.Transport
open Polynomial

theorem bounded_root {p e D : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    {P : Polynomial F} (hn : P ≠ 0) (hd : P.natDegree ≤ D)
    (hc : ∀ i, P.coeff i ^ (p^e) = P.coeff i) {y : F} (hy : P.eval y = 0) :
    y ^ (p^(e * D.factorial)) = y := by
  classical
  let φ := iterateFrobenius F p e
  have fixed : P.map φ = P := by
    ext i
    rw [coeff_map]
    exact hc i
  let S := P.roots.toFinset
  have mem (x : F) : x ∈ S ↔ P.eval x = 0 :=
    Multiset.mem_toFinset.trans (mem_roots hn)
  have closed (x : ↥S) : φ x.val ∈ S := by
    apply (mem _).mpr
    have hx := (mem _).mp x.property
    calc
      P.eval (φ x.val) = (P.map φ).eval (φ x.val) := by rw [fixed]
      _ = 0 := by rw [eval_map_apply,hx,map_zero]
  let f : ↥S → ↥S := fun x => ⟨φ x.val,closed x⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (φ.injective (congrArg Subtype.val h))
  let σ : Equiv.Perm ↥S := Equiv.ofBijective f inj.bijective_of_finite
  have size : Fintype.card ↥S ≤ D := by
    rw [Fintype.card_coe]
    exact P.roots.toFinset_card_le.trans ((card_roots' P).trans hd)
  have ord : orderOf σ ∣ D.factorial := by
    refine orderOf_dvd_card.trans ?_
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial size
  have done : σ ^ D.factorial = 1 := orderOf_dvd_iff_pow_eq_one.mp ord
  let z : ↥S := ⟨y,(mem y).mpr hy⟩
  have step (n : ℕ) : ((σ ^ n) z).val = φ^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Function.iterate_succ_apply']
      exact congrArg φ ih
  rw [← iterateFrobenius_def,iterateFrobenius_mul_apply,← step,done]
  rfl

assert_kernel_only bounded_root
end Zakharov.Transport
