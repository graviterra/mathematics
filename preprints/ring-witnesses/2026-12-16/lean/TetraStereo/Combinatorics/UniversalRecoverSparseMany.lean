import TetraStereo.Combinatorics.UniversalRecoverSparse
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A sharp lower bound within one unit of the full separation -/
namespace TetraStereo.Combinatorics.Universal.Recover.Sparse
open Finset

variable {m p q d : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

variable {r : ℕ}

theorem exists_light (L : Fin m → Fin p) {s : ℕ} (h : m < p*s) :
    ∃ i, deg L i < s := by
  by_contra! b
  have a := sum_le_sum (s := univ) (fun i _ => b i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,total] at a
  omega

/-- Sum the singleton tests along one row. Equality in the summed bound
requires equality in every cell. -/
theorem row_bound (h : Separates d L R) (hp : 1 < p) (hq : 1 < q) (i : Fin p) :
    q*d + 2*deg L i ≤ q*deg L i + m ∧
    (q*deg L i + m ≤ q*d + 2*deg L i →
      ∀ j, d + 2 * (fiber L i ∩ fiber R j).card = deg L i + deg R j) := by
  let f (j : Fin q) := d + 2 * (fiber L i ∩ fiber R j).card
  let g (j : Fin q) := deg L i + deg R j
  have a : ∑ j, f j = q*d+2*deg L i := by
    simp only [f,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
      ← mul_sum,inter_comm (fiber L i),block_sum,deg]
  have b : ∑ j, g j = q*deg L i+m := by
    simp only [g,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,total]
  have c : ∀ j ∈ univ, f j ≤ g j := fun j _ => h.pair hp hq i j
  rw [← a,← b]
  refine ⟨sum_le_sum c,fun eq j => (c j (mem_univ j)).antisymm ?_⟩
  by_contra! bad
  exact eq.not_gt (sum_lt_sum c ⟨j,mem_univ _,bad⟩)

/-- Translate the summed distance bound into a comparison of degree
deficits by eliminating the target distance. -/
theorem slack_balance (hq : 2 ≤ q) (target : d + 1 = r * (p + q - 2)) (a : ℕ) :
    p*q*r + (q-2)*(q*r) + q*a = q*d + 2*a + 2 + (q-2)*(a+1) := by
  rw [show q*d + 2*a + 2 + (q-2)*(a+1) = q*(d+1) + q*a by
    obtain _|_|q := q
    · omega
    · omega
    rw [show q.succ.succ - 2 = q by omega]
    ring, target]
  obtain _|_|q := q
  · omega
  · omega
  rw [show q.succ.succ - 2 = q by omega,show p + q.succ.succ - 2 = p + q by omega]
  ring

/-- If two or more readings are saved, every light row has exactly one
missing reading, and all of its cells must attain the bound. -/
theorem light_exact (h : Separates d L R) (hp : 2 ≤ p) (hq : 3 ≤ q)
    (target : d + 1 = r * (p + q - 2)) (cheap : m + 2 ≤ p*q*r)
    {i : Fin p} (low : deg L i < q*r) :
    deg L i + 1 = q*r ∧ ∀ j, d + 2 * (fiber L i ∩ fiber R j).card = deg L i + deg R j := by
  obtain ⟨bound,tight⟩ := row_bound h hp (by omega) i
  have balance := slack_balance (by omega : 2 ≤ q) target (deg L i)
  have weak : (q-2)*(deg L i+1) ≤ (q-2)*(q*r) := Nat.mul_le_mul_left _ low
  refine ⟨?_,tight (by omega)⟩
  by_contra! bad
  have strict : (q-2)*(deg L i+1) < (q-2)*(q*r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- Any fixed binary schedule, even with repetitions or freely assigned
residues, requires at least n−1 readings to retain distance d_full−1. -/
theorem near_full (h : Separates d L R) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (target : d + 1 = r * (p + q - 2)) : p*q*r ≤ m + 1 := by
  by_contra! cheap
  obtain ⟨i,hi⟩ := exists_light L (s := q*r) (by rw [← Nat.mul_assoc]; omega)
  obtain ⟨j,hj⟩ := exists_light R (s := p*r) (by rw [← Nat.mul_assoc,Nat.mul_comm q]; omega)
  obtain ⟨a,c⟩ := light_exact h (by omega) hq target cheap hi
  have b := (light_exact h.symm (r := r) (by omega) hp
    (by rwa [Nat.add_comm q p]) (by rwa [Nat.mul_comm q]) hj).1
  have scale : d + 1 + 2*r = p*r + q*r := by
    rw [target,Nat.mul_comm 2 r,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    ring
  have e := c j
  omega

theorem lower_209 {L : Fin m → Fin 5} {R : Fin m → Fin 7} (h : Separates 59 L R) :
    209 ≤ m := by
  have e := near_full (r := 6) h (by decide) (by decide) (by decide)
  omega

assert_kernel_only exists_light
assert_kernel_only row_bound
assert_kernel_only slack_balance
assert_kernel_only light_exact
assert_kernel_only near_full
assert_kernel_only lower_209
end TetraStereo.Combinatorics.Universal.Recover.Sparse
