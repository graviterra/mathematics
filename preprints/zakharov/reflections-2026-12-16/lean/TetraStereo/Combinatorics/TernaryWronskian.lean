import TetraStereo.Combinatorics.TernaryPencil
import Mathlib.FieldTheory.Finite.Basic

/-! # Logarithmic derivatives and simple roots -/
namespace Zakharov.Plane
open Polynomial Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A B P : (ZMod p)[X]}

theorem force_power (sep : ∀ a : ZMod p, P.rootMultiplicity a < p)
    (nz : P ≠ 0) (na : A ≠ 0) (ha : A.natDegree < p) (hb : B.natDegree < p)
    (e : P = X^p*A + B) (dv : P ∣ A * derivative P) : False := by
  have deg : P.natDegree = p + A.natDegree := by
    have d := natDegree_mul (pow_ne_zero p (X_ne_zero (R:=ZMod p))) na
    rw [natDegree_X_pow] at d
    rw [e,natDegree_add_eq_left_of_natDegree_lt (by omega),d]
  have w : A * derivative B = derivative A * B := by
    have w1 : P ∣ A * derivative B - derivative A * B := by
      convert dvd_sub dv (dvd_mul_left P (derivative A)) using 1
      rw [e,derivative_add,derivative_mul,derivative_X_pow,ZMod.natCast_self,map_zero]
      ring
    by_contra ne
    have l := natDegree_le_of_dvd w1 (sub_ne_zero.mpr ne)
    have u := natDegree_sub_le (A * derivative B) (derivative A * B)
    have m := natDegree_mul_le (p:=A) (q:=derivative B)
    have n := natDegree_mul_le (p:=derivative A) (q:=B)
    have := natDegree_derivative_le B
    have := natDegree_derivative_le A
    omega
  obtain ⟨c,hc⟩ := small_pencil na ha hb w
  apply (sep (-c)).not_ge
  apply (le_rootMultiplicity_iff nz).mpr
  refine ⟨A,?_⟩
  rw [map_neg,sub_neg_eq_add,add_pow_char,←map_pow,ZMod.pow_card,e,hc,add_mul]

variable {ι : Type} {s : Finset ι} {f : ι → (ZMod p)[X]}

theorem logarithmic (h : ∀ i ∈ s, f i ∣ A) :
    (∏ i ∈ s, f i) ∣ A * derivative (∏ i ∈ s, f i) := by
  rw [derivative_prod_finset,mul_sum]
  apply dvd_sum
  intro i hi
  obtain ⟨b,he⟩ := h i hi
  refine ⟨b * derivative (f i),?_⟩
  rw [he,← mul_prod_erase s f hi]
  ring

theorem simple_product (nz : ∀ i ∈ s, f i ≠ 0)
    (sep : ∀ i ∈ s, ∀ a, (f i).rootMultiplicity a ≤ 1)
    (a : ZMod p) : (∏ i ∈ s, f i).rootMultiplicity a ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    have h := fun j hj => nz j (mem_insert_of_mem hj)
    have ng := mul_ne_zero (nz i (mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr h)
    rw [rootMultiplicity_mul ng]
    have b := sep i (mem_insert_self _ _) a
    have := ih h (fun j hj => sep j (mem_insert_of_mem hj))
    omega

assert_kernel_only force_power
assert_kernel_only logarithmic
assert_kernel_only simple_product
end Zakharov.Plane
