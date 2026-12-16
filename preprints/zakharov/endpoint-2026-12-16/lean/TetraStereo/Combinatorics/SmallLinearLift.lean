import TetraStereo.Combinatorics.SmallLinearSparse

/-!
# Lifting a short zero pattern from a prime field

A rational basis of the homogeneous equations stays independent modulo
the prime. Every guard that does not vanish at the modular solution is
therefore outside the rational span. The same small cofactor construction
then avoids these guards over the integers.
-/

namespace Zakharov.Last
open scoped Classical

variable {I L : Type} {p : ℕ}

variable [Fact p.Prime] [Fintype L] [Fintype I] {H : ℕ}

/-- The number of columns bounds the order of every pivot. It is
independent of the number of short relations being preserved. -/
theorem span_mod (A : Matrix I L ℤ) (hH : 1 ≤ H)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hp : (Fintype.card L).factorial * H ^ Fintype.card L < p)
    (g : L → ℤ)
    (h : (fun j => (g j : ℚ)) ∈ Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row)) :
    (fun j => (g j : ZMod p)) ∈ Submodule.span (ZMod p)
      (Set.range (A.map (Int.castRingHom (ZMod p))).row) := by
  classical
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℚ (A.map (Int.castRingHom ℚ)).row
  letI : Fintype κ := Fintype.ofInjective a ha
  have hi : LinearIndependent ℚ ((A.submatrix a id).map (Int.castRingHom ℚ)).row := hli
  have hk : Fintype.card κ ≤ Fintype.card L := by
    rw [← hi.rank_matrix]
    exact Matrix.rank_le_card_width _
  have hq := (Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right hH hk)).trans_lt hp
  rw [← hsp] at h
  apply Submodule.span_mono (Set.range_comp_subset_range a
    (A.map (Int.castRingHom (ZMod p))).row)
  exact ShortMinors.saturated_mod (A.submatrix a id) (fun _ => H)
    (fun i => hA (a i)) hi (by simpa using hq) g h

/-- The source orthogonality relations force all excluded forms to
stay outside the rational span. No bound on the modular witness is needed. -/
theorem preserve_mod (A : I → L → ℤ) (hH : 1 ≤ H)
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hp : (Fintype.card L).factorial * H ^ Fintype.card L < p)
    (x : L → ZMod p) :
    ∃ y : L → ℤ, (∀ i, (∑ j, (A i j : ZMod p) * x j = 0 ↔
        ∑ j, (A i j : ℚ) * (y j : ℚ) = 0)) ∧
      ∀ j, (y j).natAbs ≤ Fintype.card I ^ 2 *
        ((Fintype.card L).factorial * H ^ Fintype.card L) := by
  let P (i : I) := ∑ j, (A i j : ZMod p) * x j = 0
  let R : Matrix {i // P i} L ℤ := Matrix.of fun i => A i.val
  let g := fun i : {i // ¬ P i} => A i.val
  have hn (i : {i // ¬ P i}) : (fun j => (g i j : ℚ)) ∉
      Submodule.span ℚ (Set.range (R.map (Int.castRingHom ℚ)).row) := by
    intro hl
    have hm := span_mod R hH (fun a => hA a.val) hp (g i) hl
    exact i.property (SmallLinear.orthogonal x (fun a => a.property) hm)
  obtain ⟨y,hy,hs,hb⟩ := SmallLinear.combine R g _
    (fun i => SmallLinear.separate_of_notMem R (g i) hH (fun a => hA a.val) (hn i)) Finset.univ
  refine ⟨y,fun i => ⟨fun h => ?_,fun h => ?_⟩,fun j => ?_⟩
  · have h' : ∑ j, A i j * y j = 0 := hy ⟨i,h⟩
    exact_mod_cast h'
  · by_contra he
    apply hs ⟨i,he⟩ (Finset.mem_univ _)
    change ∑ j, A i j * y j = 0
    exact_mod_cast h
  · rw [Finset.card_univ] at hb
    rw [pow_two]
    have hc := Fintype.card_subtype_le (fun i => ¬ P i)
    exact (hb j).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hc))

open Sparse

set_option exponentiation.threshold 50300 in
theorem lift (hL : Fintype.card L ≤ 126) (hp : 2^1048576 < p) (x : L → ZMod p) :
    ∃ y : L → ℤ, same x (fun i => (y i : ℚ)) ∧ ∀ i, (y i).natAbs ≤ 2^1005280 := by
  have hb (t : Test L (2^7170)) (j : L) : (row t j).natAbs ≤ 2^7173 :=
    (row_bound t j).trans (by decide +kernel)
  have hq : (Fintype.card L).factorial * (2^7173) ^ Fintype.card L < p := by
    have h := size (r := 1) hL (Nat.one_le_pow 50300 2 (by decide))
    rw [one_pow,one_mul] at h
    exact h.trans_lt ((Sparse.power (by decide : 1005280 ≤ 1048576)).trans_lt hp)
  obtain ⟨y,hy,hs⟩ := preserve_mod (H := 2^7173) row (Nat.one_le_pow _ _ (by decide)) hb hq x
  refine ⟨y,?_,fun j => (hs j).trans (size hL (count hL))⟩
  intro k hk f c hc
  choose z hz using fun i => decodes (c i) (hc i)
  let t : Test L (2^7170) := ⟨⟨k,Nat.lt_succ_of_le hk⟩,f,z⟩
  have ht := hy t
  rw [row_dot,row_dot] at ht
  simpa only [t,hz] using ht

assert_kernel_only span_mod
assert_kernel_only preserve_mod
assert_kernel_only lift
#print axioms Zakharov.Last.lift
end Zakharov.Last
