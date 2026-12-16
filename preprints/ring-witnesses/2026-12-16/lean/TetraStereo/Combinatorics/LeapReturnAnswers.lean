import TetraStereo.Combinatorics.LeapReturnLaw
import Mathlib.Data.Nat.Factorization.Basic

/-! # A single collision clock presents every binary question in one revolution. -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset Defect
variable {n : ℕ} [NeZero n] {w : ZMod n → Bool}

/-- All maximal schedules answer at every collision. -/
theorem at_gate (m : MaximalReturn w) {t : ℕ} (g : Gate w (t+1)) :
    (Echo w (t+1) ∨ Second w (t+1)) ∧ (Echo w (t+1) ↔ ¬Second w (t+1)) := by
  obtain ⟨h,p,hp,e⟩ := (emergent_primes w).mp m
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  have a := pr.dvd_mul.mp (d.trans ((gate_iff h t).mp g))
  have b (u : p ∣ t) (v : p ∣ t+1) : False :=
    pr.not_dvd_one ((Nat.dvd_add_right u).mp v)
  rw [second_iff,e,e]
  exact ⟨a.symm,fun v u => b u v,fun k => a.resolve_left k⟩

theorem all_questions (A : Finset ℕ) (h : A ⊆ n.primeFactors) :
    ∃ t < n, (∀ w : ZMod n → Bool, Mixed w → Gate w (t+1)) ∧
      Answers n A (n.primeFactors \ A) (t+1) := by
  let f := fun p : ℕ => p ^ n.factorization p
  let U := ∏ p ∈ A, f p
  let V := ∏ q ∈ n.primeFactors \ A, f q
  have prod : U * V = n := by
    rw [mul_comm]
    exact (prod_sdiff h (f := f)).trans (Nat.factorization_prod_pow_eq_self (NeZero.ne n))
  have cop : U.Coprime V := Nat.coprime_prod_left_iff.mpr fun p hp =>
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp (h hp)).1
        (Nat.mem_primeFactors.mp (mem_sdiff.mp hq).1).1
        (fun eq => (mem_sdiff.mp hq).2 (eq ▸ hp))
  have both : 0 < U ∧ 0 < V := by
    have e : 0 < U*V := prod.symm ▸ NeZero.pos n
    exact ⟨Nat.pos_of_mul_pos_right e,Nat.pos_of_mul_pos_left e⟩
  let z := Nat.chineseRemainder cop (U-1) 0
  have l : U ∣ z.val+1 := by
    have e := Nat.ModEq.add_right 1 z.property.1
    rw [Nat.sub_add_cancel both.1] at e
    exact Nat.modEq_zero_iff_dvd.mp (e.trans (dvd_refl U).modEq_zero_nat)
  have r := Nat.modEq_zero_iff_dvd.mp z.property.2
  have d (p : ℕ) (hp : p ∈ n.primeFactors) : p ∣ f p := by
    obtain ⟨pr,pn,nn⟩ := Nat.mem_primeFactors.mp hp
    exact dvd_pow_self p (pr.factorization_pos_of_dvd nn pn).ne'
  refine ⟨z.val,prod ▸ Nat.chineseRemainder_lt_mul cop _ _ both.1.ne' both.2.ne',?_,?_,?_⟩
  · intro w hw
    rw [gate_iff hw,← prod,mul_comm U]
    exact Nat.mul_dvd_mul r l
  · intro p hp x hx
    apply (echo_primitive (Nat.mem_primeFactors.mp (h hp)).2.1 hx _).mpr
    exact (d p (h hp)).trans ((dvd_prod_of_mem f hp).trans l)
  intro q hq y hy
  have k := (mem_sdiff.mp hq).1
  rw [second_iff,echo_primitive (Nat.mem_primeFactors.mp k).2.1 hy]
  exact (d q k).trans ((dvd_prod_of_mem f hq).trans r)

assert_kernel_only at_gate
assert_kernel_only all_questions
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
