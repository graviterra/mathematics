import TetraStereo.Combinatorics.ShortTransportPair
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A simultaneous guard on all target roots

Multiply one pair for each occurrence of a root. Including repeated
occurrences ensures divisibility even for inseparable polynomials.
The newest factor always goes on the left so that each multiplication
costs only the depth associated with that factor's degree.
-/
namespace Zakharov.Transport
open Polynomial

variable {K L : Type} [Field K] [Field L]

private theorem guard_multiset (R : Chain K L) {s D : ℕ} {x : K} (M : Multiset L)
    (cover : ∀ y ∈ M, ∃ A : K[X], ∃ B : L[X], R.Paired s A B ∧
      A.natDegree ≤ D ∧ B.natDegree ≤ D ∧ A.eval x ≠ 0 ∧ B.eval y = 0) :
    ∃ U : K[X], ∃ V : L[X], R.Paired (s + M.card*(D+2)) U V ∧
      U.natDegree ≤ M.card*D ∧ U.eval x ≠ 0 ∧ (M.map (X - C ·)).prod ∣ V := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨1,1,?_,by simp,by simp,by simp⟩
    intro i
    by_cases hi : i = 0
    · simpa [hi] using R.one s
    · simpa [coeff_one,hi] using R.zero s
  | @cons y M ih =>
    obtain ⟨A,B,h,ha,hb,hx,hy⟩ := cover y (Multiset.mem_cons_self _ _)
    obtain ⟨U,V,hu,d,e,f⟩ := ih fun z hz => cover z (Multiset.mem_cons_of_mem hz)
    refine ⟨A*U,B*V,?_,?_,?_,?_⟩
    · rw [Multiset.card_cons,Nat.succ_mul,← Nat.add_assoc]
      exact (h.mono (Nat.le_add_right _ _)).mul hu ha hb
    · rw [Multiset.card_cons,Nat.succ_mul,add_comm (M.card * D)]
      exact natDegree_mul_le.trans (Nat.add_le_add ha d)
    · rw [eval_mul]
      exact mul_ne_zero hx e
    · rw [Multiset.map_cons,Multiset.prod_cons]
      exact mul_dvd_mul (dvd_iff_isRoot.mpr hy) f

theorem guard [IsAlgClosed L] (R : Chain K L) {s D : ℕ} {x : K} {Q : L[X]}
    (hn : Q ≠ 0) (hd : Q.natDegree ≤ D)
    (cover : ∀ y : L, Q.eval y = 0 → ∃ A : K[X], ∃ B : L[X], R.Paired s A B ∧
      A.natDegree ≤ D ∧ B.natDegree ≤ D ∧ A.eval x ≠ 0 ∧ B.eval y = 0) :
    ∃ U : K[X], ∃ V : L[X], R.Paired (s + D*(D+2)) U V ∧
      U.natDegree ≤ D*D ∧ U.eval x ≠ 0 ∧ Q ∣ V := by
  obtain ⟨U,V,h,d,e,f⟩ := guard_multiset R Q.roots
    (fun y hy => cover y ((mem_roots hn).mp hy))
  have b := (card_roots' Q).trans hd
  refine ⟨U,V,h.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _),
    d.trans (Nat.mul_le_mul_right _ b),e,?_⟩
  rw [(IsAlgClosed.splits Q).eq_prod_roots,C_mul_dvd (leadingCoeff_ne_zero.mpr hn)]
  exact f

assert_kernel_only guard
#print axioms Zakharov.Transport.guard
end Zakharov.Transport
