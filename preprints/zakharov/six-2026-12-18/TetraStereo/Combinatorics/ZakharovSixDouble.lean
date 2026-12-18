import TetraStereo.ZakharovLower

/-!
# Products of intrinsic configurations

Each projection of a mixed comparison that agrees with all product
coordinates must be constant on its positive list. The product is therefore
an intrinsic configuration. Taking the second factor to be a unit segment
gives the doubling bound used in the dimension-six counts.
-/

noncomputable section
namespace Zakharov.Six

open Finset

variable {ι κ : Type} {d e m n : ℕ}

/-- Any projection into an intrinsic configuration on which agreement
holds has a constant positive list, even if several source labels have
the same image. -/
theorem constant_projection {A : Configuration κ d} (hA : UnitConfig A)
    (w : Comparison ι) (f : ι → κ)
    (hw : ∀ j, w.agrees (fun i => A (f i) j)) :
    ∀ i j, f (w.left i) = f (w.left j) := by
  intro i j
  by_contra h
  let v : Comparison κ := {
    len := w.len
    left := fun k => f (w.left k)
    mixed := ⟨i, j, h⟩
    terms := w.terms
    right := fun k => f (w.right k)
    support := by
      intro k
      obtain ⟨l, hl⟩ := w.support k
      exact ⟨l, congrArg f hl⟩
    coeff := w.coeff
    mass := w.mass }
  exact hA v hw

/-- Concatenate the coordinates for the two factors. -/
theorem product_unit {A : Configuration (Fin m) d} {B : Configuration (Fin n) e}
    (hA : UnitConfig A) (hB : UnitConfig B) : m * n ∈ lSizes (d + e) := by
  let q : Fin (m * n) ≃ Fin m × Fin n := Fintype.equivOfCardEq (by simp)
  refine ⟨fun i => Fin.append (A (q i).1) (B (q i).2), ?_⟩
  intro w hw
  have ha := constant_projection hA w (fun i => (q i).1) (fun j => by
    simpa only [Fin.append_left] using hw (Fin.castAdd e j))
  have hb := constant_projection hB w (fun i => (q i).2) (fun j => by
    simpa only [Fin.append_right] using hw (Fin.natAdd d j))
  obtain ⟨i, j, h⟩ := w.mixed
  exact h (q.injective (Prod.ext (ha i j) (hb i j)))

theorem product_bound (d e : ℕ) : L d * L e ≤ L (d + e) := by
  obtain ⟨A, hA⟩ := lAttained d
  obtain ⟨B, hB⟩ := lAttained e
  exact le_csSup (lBounded (d + e)) (product_unit hA hB)

theorem segment : UnitConfig (d := 1) (fun (i : Fin 2) _ => (i.val : ℤ)) := by
  intro w hw
  let r (i : Fin w.len) := ((w.left i).val : ℤ)
  obtain ⟨i, j, hne⟩ := w.mixed
  have ne : r i ≠ r j := by
    intro h
    apply hne
    apply Fin.ext
    exact_mod_cast (show ((w.left i).val : ℤ) = (w.left j).val from h)
  have bounds (k) : 0 ≤ r k ∧ r k ≤ 1 := by
    unfold r
    have := (w.left k).isLt
    omega
  have bi := bounds i
  have bj := bounds j
  have pos : ∑ _k : Fin w.len, (0 : ℤ) < ∑ k, r k := by
    apply sum_lt_sum (fun k _ => (bounds k).1)
    by_cases hi : r i = 0
    · exact ⟨j, mem_univ _, by omega⟩
    · exact ⟨i, mem_univ _, by omega⟩
  have small : ∑ k, r k < ∑ _k : Fin w.len, (1 : ℤ) := by
    apply sum_lt_sum (fun k _ => (bounds k).2)
    by_cases hi : r i = 1
    · exact ⟨j, mem_univ _, by omega⟩
    · exact ⟨i, mem_univ _, by omega⟩
  let z := ∑ k, w.coeff k * (w.right k).val
  have eq : ∑ k, r k = (w.len : ℤ) * z := hw 0
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, eq] at pos small
  rcases le_or_gt z 0 with hz | hz
  · exact pos.not_ge (mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg _))
  · exact small.not_ge (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))

theorem dimension_step (d : ℕ) : 2 * L d ≤ L (d + 1) := by
  obtain ⟨A, hA⟩ := lAttained d
  rw [mul_comm]
  exact le_csSup (lBounded (d + 1)) (product_unit hA segment)

end Zakharov.Six

assert_kernel_only Zakharov.Six.product_bound
assert_kernel_only Zakharov.Six.dimension_step
