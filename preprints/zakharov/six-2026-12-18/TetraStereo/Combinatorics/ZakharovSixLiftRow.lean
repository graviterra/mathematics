import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Inverse transfer of an affine reading

Lift the coefficients of a single affine reading through the exact
quotient. All equality and inequality relations between its finitely
many values hold simultaneously on a set in the ultrafilter. In
particular a nonconstant two-level reading gives the same partition
of labels over the finite rings.
-/

namespace Zakharov.Six
open Filter

variable {K : Type*} [Field K] {n d : ℕ}

private theorem dual_expansion (g : Module.Dual K (Fin d → K)) (x : Fin d → K) :
    g x = ∑ k, g (Pi.single k 1) * x k := by
  have h := congrArg g (pi_eq_sum_univ' x)
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h

private theorem same_levels (p : ℕ → ℕ) (u : Ultrafilter ℕ)
    (φ : (∀ j, ZMod (p j)) →+* K)
    (hφ : ∀ x, φ x = 0 ↔ ∀ᶠ j in (u : Filter ℕ), x j = 0)
    (Y : Fin n → ∀ j, ZMod (p j)) :
    ∀ᶠ j in (u : Filter ℕ), ∀ i l, Y i j = Y l j ↔ φ (Y i) = φ (Y l) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
  have he : φ (Y i) = φ (Y l) ↔ ∀ᶠ j in (u : Filter ℕ), Y i j = Y l j := by
    simpa only [map_sub, Pi.sub_apply, sub_eq_zero] using hφ (Y i - Y l)
  by_cases h : φ (Y i) = φ (Y l)
  · exact (he.mp h).mono fun _ hj => iff_of_true hj h
  exact ((u.em fun j => Y i j = Y l j).resolve_left (mt he.mpr h)).mono
    fun _ hj => iff_of_false hj h

/-- Lift the full partition by values of an affine reading. One pair of
affine coefficients is used for all labels at any given index. -/
theorem lift_partition (p : ℕ → ℕ) (u : Ultrafilter ℕ)
    (φ : (∀ j, ZMod (p j)) →+* K) (surj : Function.Surjective φ)
    (hφ : ∀ x, φ x = 0 ↔ ∀ᶠ j in (u : Filter ℕ), x j = 0)
    (X : ∀ j, Fin n → Fin d → ZMod (p j)) (r : Fin n → K)
    (g : Module.Dual K (Fin d → K)) (c : K)
    (hr : ∀ i, r i = c + g (fun k => φ (fun j => X j i k))) :
    ∀ᶠ j in (u : Filter ℕ),
      ∃ (y : Fin n → ZMod (p j)) (c' : ZMod (p j)) (v : Fin d → ZMod (p j)),
        (∀ i, y i = c' + ∑ k, v k * X j i k) ∧
        ∀ i l, y i = y l ↔ r i = r l := by
  obtain ⟨C, hc⟩ := surj c
  choose V hv using fun k => surj (g (Pi.single k 1))
  let Y (i : Fin n) : ∀ j, ZMod (p j) := C + ∑ k, V k * (fun j => X j i k)
  have hy (i : Fin n) : φ (Y i) = r i := by
    rw [hr, dual_expansion]
    simp only [Y, map_add, map_sum, map_mul, hc, hv]
  refine (same_levels p u φ hφ Y).mono fun j hj =>
    ⟨fun i => Y i j, C j, fun k => V k j, fun i => ?_, fun i l => ?_⟩
  · simp only [Y, Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
  · rw [hj i l, hy, hy]

/-- A nonconstant binary affine reading over the limit field descends
to a nonconstant binary affine reading on an ultrafilter-large set.
The two levels may vary with the characteristic. -/
theorem lift_row [CharZero K] (p : ℕ → ℕ) (u : Ultrafilter ℕ)
    (φ : (∀ j, ZMod (p j)) →+* K) (surj : Function.Surjective φ)
    (hφ : ∀ x, φ x = 0 ↔ ∀ᶠ j in (u : Filter ℕ), x j = 0)
    (X : ∀ j, Fin n → Fin d → ZMod (p j)) (r : Fin n → ℚ)
    (g : Module.Dual K (Fin d → K)) (c : K)
    (hr : ∀ i, (r i : K) = c + g (fun k => φ (fun j => X j i k)))
    (hn : ∃ i l, r i ≠ r l)
    (hb : ∃ a b, ∀ i, r i = a ∨ r i = b) :
    ∀ᶠ j in (u : Filter ℕ),
      ∃ (y : Fin n → ZMod (p j)) (c' : ZMod (p j)) (v : Fin d → ZMod (p j)),
        (∀ i, y i = c' + ∑ k, v k * X j i k) ∧
        (∃ i l, y i ≠ y l) ∧ (∃ a b, ∀ i, y i = a ∨ y i = b) := by
  obtain ⟨i, l, hi⟩ := hn
  obtain ⟨a, b, hb⟩ := hb
  have levels (m) : r m = r i ∨ r m = r l := by
    rcases hb i with ia|ib <;> rcases hb l with la|lb
    · exact (hi (ia.trans la.symm)).elim
    · rw [ia, lb]
      exact hb m
    · rw [ib, la]
      exact (hb m).symm
    · exact (hi (ib.trans lb.symm)).elim
  apply (lift_partition p u φ surj hφ X (fun m => (r m : K)) g c hr).mono
  rintro j ⟨y, c', v, he, hy⟩
  simp only [Rat.cast_inj] at hy
  refine ⟨y, c', v, he, ⟨i, l, mt (hy i l).mp hi⟩, y i, y l, fun m => ?_⟩
  rw [hy, hy]
  exact levels m

end Zakharov.Six
