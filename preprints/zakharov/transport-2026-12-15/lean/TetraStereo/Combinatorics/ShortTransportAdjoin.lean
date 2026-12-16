import TetraStereo.Combinatorics.ShortTransportPair

/-!
# Adjoining a pair of field elements

Depth t after adjoining x and y allows evaluation of paired polynomials
of degree at most 2^t. Their coefficients use depth 3·2^t in the old
chain, enough for one full convolution when the degree bound doubles.
-/
namespace Zakharov.Transport.Chain
open Polynomial

variable {K L : Type} [Field K] [Field L]

private theorem paired_constant {R : Chain K L} {s : ℕ} {a : K} {b : L}
    (h : R.rel s a b) : R.Paired s (C a) (C b) := by
  intro i
  rw [coeff_C,coeff_C]
  split
  · exact h
  · exact R.zero _

private theorem cost_step (s : ℕ) : 3 * 2^s + (2^s + 2) ≤ 3 * 2^(s+1) := by
  have : 0 < 2^s := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

def adjoin (R : Chain K L) (x : K) (y : L) : Chain K L where
  rel t a b := ∃ P : K[X], ∃ Q : L[X], R.Paired (3*2^t) P Q ∧
    P.natDegree ≤ 2^t ∧ Q.natDegree ≤ 2^t ∧ P.eval x = a ∧ Q.eval y = b
  zero t := ⟨C 0,C 0,paired_constant (R.zero _),by simp,by simp,eval_C,eval_C⟩
  one t := ⟨C 1,C 1,paired_constant (R.one _),by simp,by simp,eval_C,eval_C⟩
  mono := by
    rintro s t a b h ⟨P,Q,hp,d,e,u,v⟩
    have le : 2^s ≤ 2^t := Nat.pow_le_pow_right (by decide) h
    exact ⟨P,Q,hp.mono (Nat.mul_le_mul_left _ le),d.trans le,e.trans le,u,v⟩
  add := by
    rintro s a b c d ⟨P,Q,hp,i,j,u,v⟩ ⟨A,B,ha,k,l,w,z⟩
    have step : 3*2^s + 1 ≤ 3*2^(s+1) := by have := cost_step s; omega
    refine ⟨P+A,Q+B,?_,?_,?_,by rw [eval_add,u,w],by rw [eval_add,v,z]⟩
    · intro n
      rw [coeff_add,coeff_add]
      exact R.mono step (R.add (hp n) (ha n))
    · exact (natDegree_add_le_of_degree_le i k).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (natDegree_add_le_of_degree_le j l).trans (Nat.pow_le_pow_right (by decide) (by omega))
  sub := by
    rintro s a b c d ⟨P,Q,hp,i,j,u,v⟩ ⟨A,B,ha,k,l,w,z⟩
    have step : 3*2^s + 1 ≤ 3*2^(s+1) := by have := cost_step s; omega
    refine ⟨P-A,Q-B,?_,?_,?_,by rw [eval_sub,u,w],by rw [eval_sub,v,z]⟩
    · intro n
      rw [coeff_sub,coeff_sub]
      exact R.mono step (R.sub (hp n) (ha n))
    · exact (natDegree_sub_le _ _).trans
        ((max_le i k).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact (natDegree_sub_le _ _).trans
        ((max_le j l).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  mul := by
    rintro s a b c d ⟨P,Q,hp,i,j,u,v⟩ ⟨A,B,ha,k,l,w,z⟩
    refine ⟨P*A,Q*B,(hp.mul ha i j).mono (cost_step s),?_,?_,
      by rw [eval_mul,u,w],by rw [eval_mul,v,z]⟩
    · rw [pow_succ,mul_two]
      exact natDegree_mul_le.trans (Nat.add_le_add i k)
    · rw [pow_succ,mul_two]
      exact natDegree_mul_le.trans (Nat.add_le_add j l)

theorem rel_adjoin {a : K} {b : L} (R : Chain K L) (x : K) (y : L) (h : R.rel 0 a b) :
    (R.adjoin x y).rel 0 a b :=
  ⟨C a,C b,paired_constant (R.mono (Nat.zero_le _) h),by simp,by simp,eval_C,eval_C⟩

theorem adjoin_self (R : Chain K L) (x : K) (y : L) : (R.adjoin x y).rel 0 x y := by
  refine ⟨X,X,?_,by simp,by simp,eval_X,eval_X⟩
  intro i
  rw [coeff_X,coeff_X]
  split
  · exact R.one _
  · exact R.zero _

assert_kernel_only rel_adjoin
assert_kernel_only adjoin_self
#print axioms Zakharov.Transport.Chain.adjoin
end Zakharov.Transport.Chain
