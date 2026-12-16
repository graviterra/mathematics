import TetraStereo.Combinatorics.ShortLastMinor
import TetraStereo.Combinatorics.SmallLinear

/-!
# Bounded integer coordinates preserving short linear relations

Keep the zero pattern of every form with at most seven occurrences
and coefficients of magnitude at most 2^7170. Repeated labels are
allowed, so one coefficient after collecting terms can be seven times
as large. The number of different tests need only enter logarithmically
in the bit bound for the integer coordinates.
-/

namespace Zakharov.Last
open Finset
open scoped Classical

variable {I L : Type} [Fintype I] [Fintype L]

/-- Split an arbitrary finite family according to which forms annihilate x. -/
theorem preserve {H : ℕ} (A : I → L → ℤ) (hH : 1 ≤ H)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (x : L → ℚ) :
    ∃ y : L → ℤ, (∀ i, (∑ j, (A i j : ℚ) * x j = 0 ↔
        ∑ j, (A i j : ℚ) * (y j : ℚ) = 0)) ∧
      ∀ j, (y j).natAbs ≤ Fintype.card I ^ 2 *
        ((Fintype.card L).factorial * H ^ Fintype.card L) := by
  let P (i : I) := ∑ j, (A i j : ℚ) * x j = 0
  let R : Matrix {i // P i} L ℤ := Matrix.of fun i => A i.val
  let g := fun i : {i // ¬ P i} => A i.val
  obtain ⟨y,hy,hn,hb⟩ := SmallLinear.bounded R g hH (fun i => hA i.val) x
    (fun i => i.property) (fun i => i.property)
  refine ⟨y,fun i => ⟨fun h => ?_,fun h => ?_⟩,fun j => ?_⟩
  · have h' : ∑ j, A i j * y j = 0 := hy ⟨i,h⟩
    exact_mod_cast h'
  · by_contra he
    apply hn ⟨i,he⟩
    change ∑ j, A i j * y j = 0
    exact_mod_cast h
  · exact (hb j).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Fintype.card_subtype_le _) _))

namespace Sparse

abbrev Test (L : Type) (B : ℕ) :=
  Σ k : Fin 8, (Fin k.val → L) × (Fin k.val → Fin (2 * B + 1))

def decode {B : ℕ} (z : Fin (2 * B + 1)) : ℤ := (z.val : ℤ) - B

private theorem decode_bound {B : ℕ} (z : Fin (2 * B + 1)) : (decode z).natAbs ≤ B := by
  unfold decode
  omega

theorem decodes {B : ℕ} (c : ℤ) (hc : c.natAbs ≤ B) :
    ∃ z : Fin (2 * B + 1), decode z = c := by
  refine ⟨⟨(c + B).toNat,by omega⟩,?_⟩
  unfold decode
  dsimp
  omega

noncomputable def row {B : ℕ} (t : Test L B) (j : L) : ℤ :=
  ∑ i, if t.2.1 i = j then decode (t.2.2 i) else 0

omit [Fintype L] in
theorem row_bound {B : ℕ} (t : Test L B) (j : L) :
    (row t j).natAbs ≤ 7 * B := by
  let c := fun i => if t.2.1 i = j then decode (t.2.2 i) else 0
  have h (s : Finset (Fin t.1.val)) : (∑ i ∈ s, c i).natAbs ≤ s.card * B := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hc : (c i).natAbs ≤ B := by
        unfold c
        split
        · exact decode_bound _
        · simp
      rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card * B)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hc ih)
  apply (h univ).trans
  rw [card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ t.1.isLt)

theorem row_dot {K : Type} [Field K] {B : ℕ} (t : Test L B) (x : L → K) :
    ∑ j, (row t j : K) * x j = ∑ i, (decode (t.2.2 i) : K) * x (t.2.1 i) := by
  simp only [row,Int.cast_sum,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem power {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

theorem count (hL : Fintype.card L ≤ 126) :
    Fintype.card (Test L (2^7170)) ≤ 2^50300 := by
  rw [Fintype.card_sigma]
  refine (sum_le_sum (g := fun _ : Fin 8 => (2^7179)^7) ?_).trans ?_
  · intro k _
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,← mul_pow]
    have h : Fintype.card L * (2 * 2^7170 + 1) ≤ 2^7179 :=
      (Nat.mul_le_mul_right _ hL).trans (by decide +kernel)
    exact (Nat.pow_le_pow_left h _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ k.isLt))
  · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← pow_mul]
    rw [show (8 : ℕ) = 2^3 by rfl,← pow_add]
    exact power (by decide)

theorem size {k r : ℕ} (hk : k ≤ 126) (hr : r ≤ 2^50300) :
    r^2 * (k.factorial * (2^7173)^k) ≤ 2^1005280 := by
  have hf : k.factorial ≤ (2^7)^126 :=
    (Nat.factorial_le hk).trans (Nat.factorial_le_pow 126 |>.trans
      (Nat.pow_le_pow_left (by decide : 126 ≤ 2^7) _))
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hr _)
    (Nat.mul_le_mul hf (Nat.pow_le_pow_right (by positivity) hk))).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]

end Sparse

open Sparse

set_option exponentiation.threshold 7200 in
theorem sparsify (hL : Fintype.card L ≤ 126) (x : L → ℚ) :
    ∃ y : L → ℤ, same x (fun i => (y i : ℚ)) ∧ ∀ i, (y i).natAbs ≤ 2^1005280 := by
  have hb (t : Test L (2^7170)) (j : L) : (row t j).natAbs ≤ 2^7173 :=
    (row_bound t j).trans (by decide +kernel)
  obtain ⟨y,hy,hs⟩ := preserve (H := 2^7173) row (Nat.one_le_pow _ _ (by decide)) hb x
  refine ⟨y,?_,fun j => (hs j).trans (size hL (count hL))⟩
  intro k hk f c hc
  choose z hz using fun i => decodes (c i) (hc i)
  let t : Test L (2^7170) := ⟨⟨k,Nat.lt_succ_of_le hk⟩,f,z⟩
  have ht := hy t
  rw [row_dot,row_dot] at ht
  simpa only [t,hz] using ht

assert_kernel_only preserve
assert_kernel_only sparsify
#print axioms Zakharov.Last.sparsify
end Zakharov.Last
