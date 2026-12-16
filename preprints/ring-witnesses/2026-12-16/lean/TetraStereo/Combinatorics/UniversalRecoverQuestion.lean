import TetraStereo.Combinatorics.UniversalRecoverDynamics
import TetraStereo.Combinatorics.UniversalRecoverTraffic
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Which predicates can all unlike launches answer in a single tick? -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Function Defect

theorem silent (w : ZMod n → Bool) (t : ℕ) : traffic w t = 0 ↔ Echo w t := by
  simp only [traffic,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,
    forall_true_left,ite_eq_right_iff,one_ne_zero,imp_false,not_and,not_not]
  constructor
  · intro h a b ne
    simpa [tick] using (h (b-a) a (by simpa using ne)).symm
  · intro h d a ne
    simpa [tick] using (h a (a+d) ne).symm

def Second (w : ZMod n → Bool) (t : ℕ) : Prop :=
  ∀ a b, w a ≠ w b → w (tick a b t) = w b

theorem second_iff (w : ZMod n → Bool) (t : ℕ) :
    Second w (t+1) ↔ Echo w t := by
  let T := AddMonoidHom.mulLeft (-(t : ZMod n))
  have id (a b : ZMod n) : tick a b (t+1) = b + T (a-b) := by
    change a + (↑(t+1) : ZMod n)*(b-a) = b + (-(t : ZMod n))*(a-b)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,neg_mul,mul_sub,mul_sub]
    abel
  have aux : Second w (t+1) ↔ Returns w T :=
    ⟨fun h a b ne => (id b a) ▸ h b a ne.symm,fun h a b ne => by rw [id,h b a ne.symm]⟩
  rw [aux,returns_iff,echo_iff]
  constructor
  · intro h a
    simpa [T] using h a (-1)
  intro h a d
  have k := h.neg.nat_mul d.val a
  simpa [T,mul_comm] using k

/-- First-color agreement on every candidate period in A, second-color
agreement on every period in B. The same tick must work for all words. -/
def Answers (n : ℕ) (A B : Finset ℕ) (t : ℕ) : Prop :=
  (∀ p ∈ A, ∀ x, Primitive p x → Echo (register n x) t) ∧
  (∀ q ∈ B, ∀ y, Primitive q y → Second (register n y) t)

theorem program (A B : Finset ℕ)
    (ha : ∀ p ∈ A, 2 ≤ p ∧ p ∣ n) (hb : ∀ q ∈ B, 2 ≤ q ∧ q ∣ n) :
    (∃ t, Answers n A B (t+1)) ↔ ∀ p ∈ A, ∀ q ∈ B, p.Coprime q := by
  constructor
  · rintro ⟨t,l,r⟩ p hp q hq
    obtain ⟨i,u⟩ := ha p hp
    obtain ⟨j,v⟩ := hb q hq
    have a := (echo_primitive u (primitive_pulse i) (t+1)).mp (l p hp _ (primitive_pulse i))
    have b := (echo_primitive v (primitive_pulse j) t).mp
      ((second_iff _ t).mp (r q hq _ (primitive_pulse j)))
    have c : Nat.Coprime (t+1) t := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact (c.of_dvd_left a).of_dvd_right b
  intro h
  let U := ∏ p ∈ A, p
  let V := ∏ q ∈ B, q
  have cop : U.Coprime V := Nat.coprime_prod_left_iff.mpr fun p hp =>
    Nat.coprime_prod_right_iff.mpr (h p hp)
  have pos : 0 < U := Finset.prod_pos fun p hp => (show 0 < 2 by decide).trans_le (ha p hp).1
  let z := Nat.chineseRemainder cop (U-1) 0
  have l : U ∣ z.val+1 := by
    have e := Nat.ModEq.add_right 1 z.property.1
    rw [Nat.sub_add_cancel pos] at e
    exact Nat.modEq_zero_iff_dvd.mp (e.trans (dvd_refl U).modEq_zero_nat)
  have r := Nat.modEq_zero_iff_dvd.mp z.property.2
  refine ⟨z.val,?_,?_⟩
  · intro p hp x hx
    exact (echo_primitive (ha p hp).2 hx _).mpr ((dvd_prod_of_mem (fun i => i) hp).trans l)
  intro q hq y hy
  rw [second_iff,echo_primitive (hb q hq).2 hy]
  exact (dvd_prod_of_mem (fun i => i) hq).trans r

assert_kernel_only silent
assert_kernel_only second_iff
assert_kernel_only program
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
