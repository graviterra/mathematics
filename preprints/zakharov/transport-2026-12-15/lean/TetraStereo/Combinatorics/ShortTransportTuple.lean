import TetraStereo.Combinatorics.ShortTransportSelect
import TetraStereo.Combinatorics.ShortTransportAdjoin
import TetraStereo.Combinatorics.ShortTransportIntegers

/-!
# Simultaneous transfer for a finite tuple

The iteration count depends only on the number of free entries. The
last chain supports every zero test at depth 6000 with these entries
and small integer constants as inputs.
-/
namespace Zakharov.Transport
variable {K L : Type} [Field K] [Field L] [Finite K] [Infinite L] [IsAlgClosed L]

def step (t : ℕ) : ℕ :=
  reserve (3 * 2^t) (2^t) + 2^t * (2 * (2^t+1))

def depth : ℕ → ℕ
  | 0 => 6000
  | k+1 => step (depth k)

theorem le_step (t : ℕ) : t ≤ step t := by
  have := Nat.lt_two_pow_self (n := t)
  unfold step reserve
  omega

theorem depth_mono : Monotone depth :=
  monotone_nat_of_le_succ fun k => le_step (depth k)

theorem choose_target (R : Chain K L) {t : ℕ} (ok : R.Sound (step t)) (x : K) :
    ∃ y : L, (R.adjoin x y).Sound t := by
  obtain ⟨y,hy⟩ := select R (D := 2^t) (s := 3*2^t) x ok
  refine ⟨y,?_⟩
  rintro a b ⟨P,Q,hp,da,db,rfl,rfl⟩
  exact hy P Q hp da db

theorem extend {k : ℕ} (R : Chain K L) (ok : R.Sound (depth k)) (v : Fin k → K) :
    ∃ S : Chain K L, S.Sound 6000 ∧ (∀ a b, R.rel 0 a b → S.rel 0 a b) ∧
    ∃ w : Fin k → L, ∀ i, S.rel 0 (v i) (w i) := by
  induction k generalizing R with
  | zero => exact ⟨R,ok,fun _ _ e => e,Fin.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := choose_target R (t := depth k) ok (v 0)
    obtain ⟨S,os,sub,w,hw⟩ := ih _ hy (fun i => v i.succ)
    refine ⟨S,os,fun _ _ e => sub _ _ (R.rel_adjoin _ _ e),Fin.cons y w,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using sub _ _ (R.adjoin_self (v 0) y)
    | succ j => simpa using hw j

theorem transport (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] {J : Type} [Fintype J] {k : ℕ} (u : J → ZMod p)
    (hk : Fintype.card J ≤ k) (hp : height (depth k) < p) :
    ∃ S : Chain (ZMod p) F, S.Sound 6000 ∧
      (∀ z : ℤ, z.natAbs ≤ 2^2685 → S.rel 0 (z : ZMod p) (z : F)) ∧
      ∃ w : J → F, ∀ i, S.rel 0 (u i) (w i) := by
  obtain ⟨R,ok,hr⟩ := integer_chain p F _ ((height_mono (depth_mono hk)).trans_lt hp)
  let e := Fintype.equivFin J
  obtain ⟨S,os,sub,w,hw⟩ := extend R ok (u ∘ e.symm)
  refine ⟨S,os,fun z hz => sub _ _ (hr z hz),w ∘ e,fun i => ?_⟩
  simpa using hw (e i)

assert_kernel_only choose_target
assert_kernel_only extend
assert_kernel_only transport
#print axioms Zakharov.Transport.transport
end Zakharov.Transport
