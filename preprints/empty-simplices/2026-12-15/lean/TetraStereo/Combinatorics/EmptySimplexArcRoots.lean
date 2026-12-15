import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import TetraStereo.KernelOnly

/-!
# Projective evaluation columns over a prime field

A coefficient row of length h+1 defines a polynomial of degree at most h.
The last coefficient is the value at infinity. If the two highest coefficients
are zero, at most h−1 of the selected projective evaluations vanish.
-/

namespace EmptySimplexArc

open Finset Polynomial

variable {p h b : ℕ}

noncomputable def poly (z : Fin (h+1) → ZMod p) : Polynomial (ZMod p) :=
  ∑ i, C (z i) * X ^ i.val

theorem poly_coeff (z : Fin (h+1) → ZMod p) (i : Fin (h+1)) :
    (poly z).coeff i.val = z i := by
  unfold poly
  rw [finset_sum_coeff, sum_eq_single_of_mem i (mem_univ i)]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hji
    rw [coeff_C_mul_X_pow, if_neg (fun e => hji (Fin.ext e.symm))]

theorem poly_ne_zero {z : Fin (h+1) → ZMod p} (hz : z ≠ 0) : poly z ≠ 0 := by
  intro h0
  apply hz
  funext i
  rw [← poly_coeff z i, h0, coeff_zero]
  rfl

theorem degree_bound (z : Fin (h+1) → ZMod p) : (poly z).natDegree ≤ h := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [poly, finset_sum_coeff]
  exact sum_eq_zero (fun i _ => by rw [coeff_C_mul_X_pow, if_neg (by omega)])

theorem poly_add (z w : Fin (h+1) → ZMod p) : poly (z+w) = poly z + poly w := by
  simp only [poly, Pi.add_apply, map_add, add_mul, sum_add_distrib]

/-- Infinity followed by b distinct ordinary evaluations if b ≤ p. -/
noncomputable def arc (b : ℕ) (z : Fin (h+1) → ZMod p) : Fin (b+1) → ZMod p :=
  Fin.cons (z (Fin.last h)) (fun i : Fin b => (poly z).eval (i.val : ZMod p))

theorem arc_add (b : ℕ) (z w : Fin (h+1) → ZMod p) :
    arc b (z+w) = arc b z + arc b w := by
  funext i
  cases i using Fin.cases <;> simp [arc, poly_add]

theorem arc_zero (b : ℕ) :
    arc b (0 : Fin (h+1) → ZMod p) = 0 := by
  funext i
  cases i using Fin.cases <;> simp [arc, poly]

section
variable [Fact p.Prime]

private theorem affine_roots (hb : b ≤ p) {z : Fin (h+1) → ZMod p} (hz : z ≠ 0) :
    (∑ i : Fin b, if (poly z).eval (i.val : ZMod p) = 0 then 1 else 0 : ℕ) ≤
    (poly z).natDegree := by
  rw [sum_boole]
  let rootsOnLine := (poly z).roots.toFinset
  have bound : rootsOnLine.card ≤ (poly z).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  apply le_trans _ bound
  apply card_le_card_of_injOn (fun i : Fin b => (i.val : ZMod p))
  · intro i hi
    have he : (poly z).eval (i.val : ZMod p) = 0 := by simpa using hi
    exact Multiset.mem_toFinset.mpr ((mem_roots (poly_ne_zero hz)).mpr he)
  · intro i _ j _ he
    have hv := congrArg ZMod.val he
    change (i.val : ZMod p).val = (j.val : ZMod p).val at hv
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hb),
        ZMod.val_natCast_of_lt (j.isLt.trans_le hb)] at hv
    exact Fin.ext hv

/-- The coefficient one below the top. -/
def second (z : Fin (h+1) → ZMod p) := z ⟨h-1, by omega⟩

/-- At most h zero positions, with one less possible when the top two vanish. -/
theorem arc_missing (hb : b ≤ p) {z : Fin (h+1) → ZMod p} (hz : z ≠ 0) :
    (∑ i, if arc b z i = 0 then 1 else 0 : ℕ) +
      (if z (Fin.last h) = 0 ∧ second z = 0 then 1 else 0) ≤ h := by
  rw [Fin.sum_univ_succ]
  simp only [arc, Fin.cons_zero, Fin.cons_succ]
  have hf := affine_roots hb hz
  have hd := degree_bound z
  have lead : (poly z).coeff (poly z).natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (poly_ne_zero hz)
  by_cases ht : z (Fin.last h) = 0
  · have dlt : (poly z).natDegree ≠ h := by
      intro he
      apply lead
      rw [he]
      exact (poly_coeff z (Fin.last h)).trans ht
    by_cases hs : second z = 0
    · have dlt' : (poly z).natDegree ≠ h-1 := by
        intro he
        apply lead
        rw [he]
        exact (poly_coeff z ⟨h-1, by omega⟩).trans hs
      rw [if_pos ht, if_pos ⟨ht,hs⟩]
      omega
    · rw [if_pos ht, if_neg (fun e => hs e.2)]
      omega
  · rw [if_neg ht, if_neg (fun e => ht e.1)]
    omega

end

assert_kernel_only poly_coeff
assert_kernel_only poly_ne_zero
assert_kernel_only degree_bound
assert_kernel_only arc_missing

end EmptySimplexArc
