import TetraStereo.Combinatorics.ShortTransportShape

/-!
# Keeping the target coordinates inside finite fields

Track a common iterate of Frobenius that fixes every target entry
of the chain. It persists on adjoining a fixed element.
-/
namespace Zakharov.Transport
open Polynomial
variable {K F : Type} [Field K] [Field F] {p e : ℕ}

theorem fixed_multiple {y : F} (h : y ^ (p^e) = y) (k : ℕ) :
    y ^ (p^(e*k)) = y := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,h]

def Chain.Fixed (R : Chain K F) (p e : ℕ) : Prop :=
  ∀ ⦃s a b⦄, R.rel s a b → b ^ (p^e) = b

variable {R : Chain K F}

theorem Chain.Fixed.multiple (h : R.Fixed p e) (k : ℕ) : R.Fixed p (e*k) :=
  fun _ _ _ hb => fixed_multiple (h hb) k

variable [Fact p.Prime] [CharP F p]

theorem Chain.Fixed.adjoin (h : R.Fixed p e) (x : K)
    {y : F} (hy : y ^ (p^e) = y) : (R.adjoin x y).Fixed p e := by
  rintro s _ _ ⟨P,Q,hp,_,_,rfl,rfl⟩
  let f := iterateFrobenius F p e
  have hQ : Q.map f = Q := by
    ext i
    rw [coeff_map]
    exact h (hp i)
  change f (Q.eval y) = Q.eval y
  have fy : f y = y := hy
  rw [← eval_map_apply,hQ,fy]

theorem fixed_int (z : ℤ) : (z : F) ^ (p^e) = (z : F) :=
  map_intCast (iterateFrobenius F p e) z

theorem start_fixed : (sameIntegers K F).Fixed p 1 := by
  rintro s _ _ ⟨z,_,rfl,rfl⟩
  exact fixed_int z

def factor (D : ℕ) : ℕ := D.factorial * 2

theorem factor_pos (D : ℕ) : 0 < factor D :=
  Nat.mul_pos (Nat.factorial_pos _) (by decide)

assert_kernel_only Chain.Fixed.adjoin
assert_kernel_only start_fixed
end Zakharov.Transport
