import TetraStereo.KernelOnly
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# One-sided moment recovery for a finite positive mixture

The signed weight is rival minus reference on the union of their nodes.
Negative weights are allowed only at the reference nodes. After the first
2r moments agree, a nonzero difference has strictly positive moment 2r.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.ScaleMoments

open Finset

def moment (s : Finset ℝ) (w : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∑ x ∈ s, w x * x^j

private theorem shift (s : Finset ℝ) (w : ℝ → ℝ) (a : ℝ) (j : ℕ) :
    moment s (fun x => w x * (x-a)^2) j =
      moment s w (j+2) - 2*a * moment s w (j+1) + a^2 * moment s w j := by
  unfold moment
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- Squaring one linear factor removes one allowed negative node. -/
theorem recover (s t : Finset ℝ) (ht : t ⊆ s) (w : ℝ → ℝ)
    (hp : ∀ x ∈ s, x ∉ t → 0 ≤ w x)
    (hz : ∀ j < 2*t.card, moment s w j = 0)
    (hl : moment s w (2*t.card) ≤ 0) : ∀ x ∈ s, w x = 0 := by
  classical
  induction t using Finset.induction_on generalizing w with
  | empty =>
    simp only [card_empty, mul_zero, moment, pow_zero, mul_one] at hl
    have hn (x : ℝ) (hx : x ∈ s) := hp x hx (notMem_empty x)
    exact (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hl (sum_nonneg hn))
  | @insert a t ha ih =>
    rw [card_insert_of_notMem ha] at hz hl
    let v := fun x => w x * (x-a)^2
    have hsub : t ⊆ s := (subset_insert _ _).trans ht
    have hv (x : ℝ) (hx : x ∈ s) (hn : x ∉ t) : 0 ≤ v x := by
      by_cases e : x = a
      · simp [v,e]
      · exact mul_nonneg (hp x hx (by simp [e,hn])) (sq_nonneg _)
    have hm (j : ℕ) (hj : j ≤ 2*t.card) : moment s v j = moment s w (j+2) := by
      unfold v
      rw [shift, hz j (by omega), hz (j+1) (by omega), mul_zero, mul_zero, sub_zero, add_zero]
    have hzero : ∀ x ∈ s, v x = 0 := by
      apply ih hsub v hv
      · intro j hj
        rw [hm j hj.le, hz _ (by omega)]
      · rw [hm _ le_rfl, show 2*t.card+2 = 2*(t.card+1) by omega]
        exact hl
    have haway (x : ℝ) (hx : x ∈ s) (hne : x ≠ a) : w x = 0 :=
      (mul_eq_zero.mp (hzero x hx)).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr hne))
    intro x hx
    by_cases he : x = a
    · subst x
      have h := hz 0 (by omega)
      simp only [moment, pow_zero, mul_one] at h
      rwa [sum_eq_single_of_mem a hx haway] at h
    · exact haway x hx he

theorem strict (s t : Finset ℝ) (ht : t ⊆ s) (w : ℝ → ℝ)
    (hp : ∀ x ∈ s, x ∉ t → 0 ≤ w x)
    (hz : ∀ j < 2*t.card, moment s w j = 0)
    (hne : ∃ x ∈ s, w x ≠ 0) : 0 < moment s w (2*t.card) := by
  obtain ⟨x,hx,hw⟩ := hne
  exact lt_of_not_ge fun h => hw (recover s t ht w hp hz h x hx)

assert_kernel_only recover
assert_kernel_only strict
end TetraStereo.Engine.RingSaddle.Passage.ScaleMoments
end
