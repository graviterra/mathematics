import TetraStereo.Combinatorics.ShortTransportPair

/-! # Fixed points of powers of Frobenius

Separability and splitting give the exact size of the fixed set.
Doubling the exponent therefore supplies a strictly new element.
-/
namespace Zakharov.Transport
open Polynomial

theorem fixed_size (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    Nat.card {y : AlgebraicClosure (ZMod p) // y ^ (p^e) = y} = p^e := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let f : K[X] := X ^ (p^e) - X
  have hp := (Fact.out : p.Prime).one_lt
  have hn : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ he.ne' hp
  have hs : f.Separable := by
    have dvd : p ∣ p ^ e := dvd_pow (dvd_refl p) he.ne'
    simpa [f,K,sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C' p _ (1 : AlgebraicClosure (ZMod p)) (-1) 0 dvd (by simp)
  have mem (y : K) : y ^ (p^e) = y ↔ y ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
    simp [f,sub_eq_zero]
  let eq : {y : K // y ^ (p^e) = y} ≃ ↥f.roots.toFinset := Equiv.subtypeEquivRight mem
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots hs),IsAlgClosed.card_roots_eq_natDegree]
  exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ he.ne' hp

theorem escape {p e : ℕ} [Fact p.Prime] (he : 0 < e) :
    ∃ y : AlgebraicClosure (ZMod p), y ^ (p^(e * 2)) = y ∧ y ^ (p^e) ≠ y := by
  by_contra! h
  let S (m : ℕ) := {y : AlgebraicClosure (ZMod p) // y ^ (p^m) = y}
  letI : Finite (S e) := Nat.finite_of_card_ne_zero
    ((fixed_size p e he).trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let g : S (e*2) → S e := fun y => ⟨y.val,h _ y.property⟩
  have le := Nat.card_le_card_of_injective g (fun _ _ heq =>
    Subtype.ext (congrArg (fun a : S e => a.val) heq))
  unfold S at le
  rw [fixed_size _ _ (by omega),fixed_size _ _ he] at le
  exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega : e < e*2)).not_ge le

assert_kernel_only fixed_size
assert_kernel_only escape
#print axioms Zakharov.Transport.fixed_size
#print axioms Zakharov.Transport.escape
end Zakharov.Transport
