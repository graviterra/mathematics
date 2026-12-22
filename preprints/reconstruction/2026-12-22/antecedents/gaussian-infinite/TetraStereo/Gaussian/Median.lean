import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith

/-! The median obstruction in Section 3.1. The two witness ranks and six
one-sided bounds come from the pairwise Gaussian calculations. -/
namespace Gaussian.Median

variable {L : Type*} [Lattice L] {d : L → ℝ} {U V W H K : L}

/-- Each successive join costs at most the rank escaping H. Each successive
meet loses at most the part of K missed by the next cut. -/
theorem bounds (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (hH : d H = 2 / 3) (hK : d K = 1 / 3)
    (eu : d U - d (U ⊓ H) ≤ 1 / 18) (ev : d V - d (V ⊓ H) ≤ 1 / 18)
    (ew : d W - d (W ⊓ H) ≤ 1 / 18)
    (lu : d K - d (K ⊓ U) ≤ 1 / 18) (lv : d K - d (K ⊓ V) ≤ 1 / 18)
    (lw : d K - d (K ⊓ W) ≤ 1 / 18) :
    d (U ⊔ V ⊔ W) ≤ 5 / 6 ∧ 1 / 6 ≤ d (U ⊓ V ⊓ W) := by
  constructor
  · have step (A X : L) (ha : H ≤ A) : d (A ⊔ X) + d (X ⊓ H) ≤ d A + d X := by
      rw [← modular A X, inf_comm X H]
      exact add_le_add le_rfl (mono (inf_le_inf ha le_rfl))
    have h₁ := step H U le_rfl
    have h₂ := step (H ⊔ U) V le_sup_left
    have h₃ := step (H ⊔ U ⊔ V) W (le_sup_left.trans le_sup_left)
    have h₄ := mono (show U ⊔ V ⊔ W ≤ H ⊔ U ⊔ V ⊔ W from
      sup_le_sup (sup_le_sup le_sup_right le_rfl) le_rfl)
    linarith only [hH, eu, ev, ew, h₁, h₂, h₃, h₄]
  · have step (A X : L) (ha : A ≤ K) : d A - d (A ⊓ X) ≤ d K - d (K ⊓ X) := by
      linarith only [modular A X, modular K X, mono (sup_le_sup ha (le_refl X))]
    have h₁ := step (K ⊓ U) V inf_le_left
    have h₂ := step (K ⊓ U ⊓ V) W (inf_le_left.trans inf_le_left)
    have h₃ := mono (show K ⊓ U ⊓ V ⊓ W ≤ U ⊓ V ⊓ W from
      inf_le_inf (inf_le_inf inf_le_right le_rfl) le_rfl)
    linarith only [hK, lu, lv, lw, h₁, h₂, h₃]

/-- The distributivity defect is the shortfall of the join-minus-meet
rank from the inclusion-exclusion prediction based on singles and pairs. -/
theorem defect_identity (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (U V W : L) :
    d (W ⊓ (U ⊔ V)) - d ((W ⊓ U) ⊔ (W ⊓ V)) =
      (d U + d V + d W) - (d (U ⊓ V) + d (U ⊓ W) + d (V ⊓ W)) -
        (d (U ⊔ V ⊔ W) - d (U ⊓ V ⊓ W)) := by
  have meet : (W ⊓ U) ⊓ (W ⊓ V) = U ⊓ V ⊓ W := by
    apply le_antisymm
    · exact le_inf (inf_le_inf inf_le_right inf_le_right) (inf_le_left.trans inf_le_left)
    · exact le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
        (le_inf inf_le_right (inf_le_left.trans inf_le_right))
  have h₁ := modular (U ⊔ V) W
  rw [inf_comm (U ⊔ V) W] at h₁
  have h₂ := modular (W ⊓ U) (W ⊓ V)
  rw [meet] at h₂
  rw [inf_comm U W, inf_comm V W]
  linarith only [modular U V, h₁, h₂]

/-- The median data force a distributivity defect of at least one twelfth. -/
theorem obstruction (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (hU : d U = 1 / 2) (hV : d V = 1 / 2) (hW : d W = 1 / 2)
    (uv : d (U ⊓ V) = 1 / 4) (uw : d (U ⊓ W) = 1 / 4) (vw : d (V ⊓ W) = 1 / 4)
    (hH : d H = 2 / 3) (hK : d K = 1 / 3)
    (eu : d U - d (U ⊓ H) ≤ 1 / 18) (ev : d V - d (V ⊓ H) ≤ 1 / 18)
    (ew : d W - d (W ⊓ H) ≤ 1 / 18)
    (lu : d K - d (K ⊓ U) ≤ 1 / 18) (lv : d K - d (K ⊓ V) ≤ 1 / 18)
    (lw : d K - d (K ⊓ W) ≤ 1 / 18) :
    d (U ⊔ V ⊔ W) ≤ 5 / 6 ∧ 1 / 6 ≤ d (U ⊓ V ⊓ W) ∧
      1 / 12 ≤ d (W ⊓ (U ⊔ V)) - d ((W ⊓ U) ⊔ (W ⊓ V)) := by
  obtain ⟨upper, lower⟩ := bounds mono modular hH hK eu ev ew lu lv lw
  refine ⟨upper, lower, ?_⟩
  rw [defect_identity modular U V W]
  linarith only [hU, hV, hW, uv, uw, vw, upper, lower]

#print axioms bounds
#print axioms defect_identity
#print axioms obstruction
end Gaussian.Median
