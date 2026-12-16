import TetraStereo.Combinatorics.ShortTransportPair
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Simultaneous pseudo-remainders

A step multiplies by leading coefficients, shifts coefficients without
arithmetic, and subtracts. Thus each degree drop costs two levels in
the chain. Scalar multiplication by the nonzero leading coefficient
preserves vanishing at a source root and divisibility on the target.
-/
namespace Zakharov.Transport
open Polynomial

variable {K L : Type} [Field K] [Field L]
  {s D : ℕ} {P A : K[X]} {Q B : L[X]} {x : K}

private theorem cancel_eval (hn : P ≠ 0) (h : P.natDegree ≤ A.natDegree)
    (root : P.eval x = 0) :
    (P.cancelLeads A).eval x = 0 ↔ A.eval x = 0 := by
  simp [Polynomial.cancelLeads,Nat.sub_eq_zero_of_le h,root,leadingCoeff_ne_zero.mpr hn]

private theorem cancel_div (hn : Q ≠ 0) (h : Q.natDegree ≤ B.natDegree) :
    Q ∣ Q.cancelLeads B ↔ Q ∣ B := by
  rw [Polynomial.cancelLeads,Nat.sub_eq_zero_of_le h,pow_zero,mul_one,
    dvd_sub_left (dvd_mul_left Q _),Polynomial.dvd_C_mul (leadingCoeff_ne_zero.mpr hn)]

private theorem paired_cancel (R : Chain K L)
    (hp : R.Paired s P Q) (ha : R.Paired s A B) (ok : R.Sound s) :
    R.Paired (s+2) (P.cancelLeads A) (Q.cancelLeads B) := by
  have lp : R.rel s P.leadingCoeff Q.leadingCoeff := by
    rw [leadingCoeff,leadingCoeff,hp.degree ok]
    exact hp _
  have la : R.rel s A.leadingCoeff B.leadingCoeff := by
    rw [leadingCoeff,leadingCoeff,ha.degree ok]
    exact ha _
  intro i
  simp only [Polynomial.cancelLeads,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_pow_mul',
    hp.degree ok,ha.degree ok]
  apply R.sub
  · apply R.mul lp
    split
    · exact ha _
    · exact R.zero s
  · apply R.mul la
    split
    · exact hp _
    · exact R.zero s

theorem remainder (R : Chain K L) (hp : R.Paired s P Q) (ha : R.Paired s A B)
    (hn : P ≠ 0) (pos : 0 < P.natDegree) (root : P.eval x = 0) (bd : A.natDegree ≤ D)
    (ok : R.Sound (s + 2*(D+1))) :
    ∃ U : K[X], ∃ V : L[X], R.Paired (s + 2*(D+1)) U V ∧ U.natDegree < P.natDegree ∧
      (U.eval x = 0 ↔ A.eval x = 0) ∧ (Q ∣ V ↔ Q ∣ B) := by
  induction D generalizing s A B with
  | zero => exact ⟨A,B,ha.mono (by omega),by omega,Iff.rfl,Iff.rfl⟩
  | succ D ih =>
    by_cases lt : A.natDegree < P.natDegree
    · exact ⟨A,B,ha.mono (by omega),lt,Iff.rfl,Iff.rfl⟩
    have h := le_of_not_gt lt
    have sound : R.Sound s := ok.down (by omega)
    have h' : Q.natDegree ≤ B.natDegree := by rw [← hp.degree sound,← ha.degree sound]; exact h
    have step := paired_cancel R hp ha sound
    have drop := natDegree_cancelLeads_lt_of_natDegree_le_natDegree h (pos.trans_le h)
    have eq : s + 2*(D+1+1) = s+2 + 2*(D+1) := by omega
    rw [eq] at ok ⊢
    obtain ⟨U,V,hUV,small,source,target⟩ :=
      ih (hp.mono (by omega)) step (by omega) ok
    exact ⟨U,V,hUV,small,source.trans (cancel_eval hn h root),
      target.trans (cancel_div ((hp.nz sound).mp hn) h')⟩

assert_kernel_only remainder
end Zakharov.Transport
