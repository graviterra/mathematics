import TetraStereo.ZakharovLower
import Mathlib.Data.Fintype.EquivFin

/-!
# Binary affine projections over a prime field

On a level set of an affine reading, a zero sum of length p after deleting
a pivot coordinate automatically vanishes in the original space. Thus both
levels of a nonconstant binary reading have size at most the lower-dimensional
weak maximum at the same prime.
-/

namespace Zakharov.Six
open EmptySimplexPacking Finset

variable {p d n : ℕ}

/-- Project a hollow family in a hyperplane along a coordinate with nonzero
coefficient. The common value of the linear form need not be zero. -/
theorem hollow_hyperplane {ι : Type} (hp : p.Prime) {X : ι → Fin (d+1) → ZMod p}
    (hX : Hollow p X) {v : Fin (d+1) → ZMod p} {t : Fin (d+1)} (ht : v t ≠ 0)
    {b : ZMod p} (hb : ∀ i, ∑ k, v k * X i k = b) :
    Hollow p (fun i k => X i (t.succAbove k)) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro f hf
  apply hX f
  have off (k : Fin (d+1)) (hk : k ≠ t) : ∑ j, X (f j) k = 0 := by
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa only [sum_apply, Pi.zero_apply] using congrFun hf r
  have hz : ∑ k, v k * (∑ j, X (f j) k) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [hb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  rw [sum_eq_single t (fun k _ hk => by rw [off k hk, mul_zero])
    (fun h => (h (mem_univ _)).elim)] at hz
  funext k
  rw [sum_apply, Pi.zero_apply]
  by_cases hk : k = t
  · subst k
    exact (mul_eq_zero.mp hz).resolve_left ht
  · exact off k hk

/-- Every subset of a single affine level satisfies the lower-dimensional
bound. -/
theorem finite_level (hp : p.Prime) {X : Fin n → Fin (d+1) → ZMod p}
    (hX : Hollow p X) {v : Fin (d+1) → ZMod p} {t : Fin (d+1)} (ht : v t ≠ 0)
    (s : Finset (Fin n)) {b : ZMod p} (hb : ∀ i ∈ s, ∑ k, v k * X i k = b) :
    s.card ≤ weak p d := by
  let Y (i : Fin s.card) := X (s.equivFin.symm i).val
  have hY : Hollow p Y := by
    intro f hf i j
    apply s.equivFin.symm.injective
    apply Subtype.ext
    exact hX (fun r => (s.equivFin.symm (f r)).val) hf i j
  apply le_csSup (wBounded hp d)
  exact ⟨_, hollow_hyperplane hp hY ht (fun i => hb _ (s.equivFin.symm i).property)⟩

/-- A nonconstant binary affine projection costs at most twice the weak
maximum in one lower dimension. -/
theorem finite_binary (hp : p.Prime) {X : Fin n → Fin (d+1) → ZMod p}
    (hX : Hollow p X) (c : ZMod p) (v : Fin (d+1) → ZMod p) (y : Fin n → ZMod p)
    (he : ∀ i, y i = c + ∑ k, v k * X i k)
    (hn : ∃ i j, y i ≠ y j) (hb : ∃ a b, ∀ i, y i = a ∨ y i = b) :
    n ≤ 2 * weak p d := by
  classical
  have pivot : ∃ t, v t ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨i, j, hd⟩ := hn
    apply hd
    simp [he, h]
  obtain ⟨t, ht⟩ := pivot
  obtain ⟨a, b, h⟩ := hb
  have ha := finite_level hp hX ht (univ.filter fun i => y i = a) (b := a-c) (by
    intro i hi
    rw [← (mem_filter.mp hi).2, he i, add_sub_cancel_left])
  have hz := finite_level hp hX ht (univ.filter fun i => y i ≠ a) (b := b-c) (by
    intro i hi
    rw [← (h i).resolve_left (mem_filter.mp hi).2, he i, add_sub_cancel_left])
  have sum := Nat.add_le_add ha hz
  rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin, ← two_mul] at sum
  exact sum

end Zakharov.Six
