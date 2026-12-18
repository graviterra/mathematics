import TetraStereo.Combinatorics.ZakharovSixReadings
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The zero- and one-dimensional rational projections

A level strictly between two others is the mean of a list using every
label. It suffices to repeat the whole array and one compensating endpoint.
-/

noncomputable section
namespace Zakharov.Six
open Finset
open scoped Classical

theorem used_of_left {ι : Type} (w : Comparison ι) (i : Fin w.len) : w.left i ∈ used w :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

variable {n : ℕ} {P : Type}

/-- A surjective list of mean equal to any one label witnesses activity
of the entire support. -/
theorem active_mean (hn : 2 ≤ n) (X : Fin n → P → ℚ) {T : Type} [Fintype T]
    (f : T → Fin n) (hf : Function.Surjective f) (c : Fin n)
    (h : ∀ j, ∑ k, (X (f k) j - X c j) = 0) : Active X univ := by
  let e := Fintype.equivFin T
  let a := f ∘ e.symm
  have ha : Function.Surjective a := hf.comp e.symm.surjective
  obtain ⟨i, hi⟩ := ha ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := ha ⟨1, by omega⟩
  let w : Comparison (Fin n) := {
    len := Fintype.card T
    left := a
    mixed := ⟨i, j, by rw [hi, hj]; intro he; exact Nat.zero_ne_one (congrArg Fin.val he)⟩
    terms := Unit
    right := fun _ => c
    coeff := fun _ => 1
    support := fun _ => ha c
    mass := by simp }
  refine ⟨w, ?_, ?_⟩
  · ext x
    obtain ⟨k, hk⟩ := ha x
    exact iff_of_true (hk ▸ used_of_left w k) (mem_univ _)
  ext k
  simp only [weight, Pi.zero_apply, smul_eq_mul]
  rw [delta_sum]
  have hm : ∑ x, (X (a x) k - X c k) = 0 := by
    rw [← Equiv.sum_comp e]
    simpa [a] using h k
  simpa [w, sum_sub_distrib] using hm

theorem zero_active (hn : 2 ≤ n) (X : Fin n → Fin 0 → ℚ) : Active X univ :=
  active_mean hn X id Function.surjective_id ⟨0, by omega⟩ (fun j => Fin.elim0 j)

theorem segment_active (hn : 2 ≤ n) (X : Fin n → Fin 1 → ℚ) (l c r : Fin n)
    (hl : X l 0 < X c 0) (hr : X c 0 < X r 0) : Active X univ := by
  let S := ∑ i, (X i 0 - X c 0)
  have balance : ∃ b : Fin n, ∃ t : ℚ, 0 ≤ t ∧ S + t * (X b 0 - X c 0) = 0 := by
    rcases le_total 0 S with hs | hs
    · refine ⟨l, S / (X c 0 - X l 0), div_nonneg hs (sub_nonneg.mpr hl.le), ?_⟩
      rw [← neg_sub (X c 0), mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne')]
      exact add_neg_cancel _
    · refine ⟨r, -S / (X r 0 - X c 0), div_nonneg (neg_nonneg.mpr hs) (sub_nonneg.mpr hr.le), ?_⟩
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hr.ne'), add_neg_cancel]
  obtain ⟨b, t, ht, he⟩ := balance
  let f : (Fin t.den × Fin n) ⊕ Fin t.num.toNat → Fin n := Sum.elim Prod.snd (fun _ => b)
  refine active_mean hn X f (fun i => ⟨.inl (⟨0, t.den_pos⟩, i), rfl⟩) c ?_
  intro j
  rw [Subsingleton.elim j 0]
  have hn' : 0 ≤ t.num := Rat.num_nonneg.mpr ht
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have ht' : (t.num.toNat : ℚ) = t * t.den := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn']
    exact (div_eq_iff hd).mp t.num_div_den
  simp only [f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ht']
  change (t.den : ℚ) * S + _ = _
  linear_combination (t.den : ℚ) * he

theorem binary_of_inactive (hn : 2 ≤ n) (X : Fin n → Fin 1 → ℚ)
    (hi : ¬ Active X univ) : ∃ a b : ℚ, ∀ i, X i 0 = a ∨ X i 0 = b := by
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨l, _, hl⟩ := exists_min_image univ (fun i => X i 0) ne
  obtain ⟨r, _, hr⟩ := exists_max_image univ (fun i => X i 0) ne
  refine ⟨X l 0, X r 0, fun i => ?_⟩
  by_contra! h
  exact hi (segment_active hn X l i r ((hl i (mem_univ _)).lt_of_ne h.1.symm)
    ((hr i (mem_univ _)).lt_of_ne h.2))

end Zakharov.Six
