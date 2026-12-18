import TetraStereo.Combinatorics.PhaseLimit
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Small simultaneous lifts of homogeneous modular solutions

By pigeonholing scalar multiples we can choose one nonzero rescaling that has
small signed representatives at every coordinate. Once the box is sufficiently
small, every prescribed linear relation holds over the integers. Any
homogeneous polynomial required to be nonzero stays nonzero by reduction.
-/

namespace Zakharov.Specialize
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {p : ℕ}

omit [Fintype ι] in
private theorem interval {x y m : ℕ} (hp : 0 < p)
    (h : x * m / p = y * m / p) :
    (↑x - (y : ℤ)).natAbs * m < p := by
  have hx := Nat.mod_add_div (x*m) p
  have hy := Nat.mod_add_div (y*m) p
  have hxy := Nat.mod_lt (x*m) hp
  have hyx := Nat.mod_lt (y*m) hp
  rw [h] at hx
  rw [← Int.natAbs_natCast m, ← Int.natAbs_mul, sub_mul, ← Int.natCast_mul, ← Int.natCast_mul]
  omega

theorem shrink [NeZero p] (v : ι → ZMod p) {m : ℕ} (hm : 0 < m)
    (big : m^Fintype.card ι < p) :
    ∃ (k : ZMod p) (y : ι → ℤ), k ≠ 0 ∧
      (∀ i, (y i : ZMod p) = k * v i) ∧ (∀ i, (y i).natAbs * m < p) := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  let bucket (x : ZMod p) : Fin m := ⟨x.val*m / p, by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm m p]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hm⟩
  let code (a : ZMod p) (i : ι) := bucket (a*v i)
  have hc : Fintype.card (ι → Fin m) < Fintype.card (ZMod p) := by
    simpa [Fintype.card_fun,ZMod.card] using big
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  refine ⟨a-b, fun i => ↑(a*v i).val - ↑(b*v i).val, sub_ne_zero.mpr ne, ?_, ?_⟩
  · intro i
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_mul]
  · intro i
    exact interval hp (congrArg Fin.val (congrFun eq i))

private theorem small_sum (y a : ι → ℤ) {m : ℕ} (hp : 0 < p)
    (hy : ∀ i, (y i).natAbs * m < p)
    (hb : ∑ i, (a i).natAbs < m) :
    (∑ i, a i * y i).natAbs < p := by
  have aux (s : Finset ι) :
      (∑ i ∈ s, a i * y i).natAbs * m ≤ (∑ i ∈ s, (a i).natAbs) * p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, add_mul]
      apply le_trans (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _))
      rw [add_mul, Int.natAbs_mul,Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hy i).le) ih
  have hlt := (aux univ).trans_lt (Nat.mul_lt_mul_of_pos_right hb hp)
  rw [Nat.mul_comm m p] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

theorem exact_rows [NeZero p] {m : ℕ} (v : ι → ZMod p) (k : ZMod p) (y a : ι → ℤ)
    (hc : ∀ i, (y i : ZMod p) = k * v i)
    (hy : ∀ i, (y i).natAbs * m < p)
    (hb : ∑ i, (a i).natAbs < m) (hr : ∑ i, (a i : ZMod p) * v i = 0) :
    ∑ i, a i * y i = 0 := by
  have hm : ((∑ i, a i * y i : ℤ) : ZMod p) = 0 := by
    simp only [Int.cast_sum,Int.cast_mul,hc,mul_left_comm _ k,← mul_sum, hr,mul_zero]
  by_contra hn
  have hh := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm) hn
  rw [Int.natAbs_natCast] at hh
  exact not_lt_of_ge hh (small_sum y a (Nat.pos_of_ne_zero (NeZero.ne p)) hy hb)

theorem lift {κ : Type} [Fintype κ] (A : κ → ι → ℤ)
    (v : ι → ZMod p) [NeZero p]
    (big : (1 + ∑ t, ∑ i, (A t i).natAbs)^Fintype.card ι < p)
    (hr : ∀ t, ∑ i, (A t i : ZMod p) * v i = 0) :
    ∃ (k : ZMod p) (y : ι → ℤ), k ≠ 0 ∧
      (∀ i, (y i : ZMod p) = k * v i) ∧ (∀ t, ∑ i, A t i * y i = 0) := by
  obtain ⟨k,y,hk,hc,hy⟩ := shrink v (by omega) big
  refine ⟨k,y,hk,hc, fun t => exact_rows v k y (A t) hc hy ?_ (hr t)⟩
  have h := single_le_sum (f:= fun t => ∑ i, (A t i).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ t)
  exact lt_of_le_of_lt h (Nat.lt_add_of_pos_left (by decide : 0 < 1))

assert_kernel_only Zakharov.Specialize.shrink
assert_kernel_only Zakharov.Specialize.lift
end Zakharov.Specialize
