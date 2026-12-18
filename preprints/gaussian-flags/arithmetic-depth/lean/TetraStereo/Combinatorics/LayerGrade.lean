import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The joint upper-tail profile of two flags increases on passage to a
filtration grading. The profile on either flag separately stays unchanged.
Therefore the unnormalized squared defect cannot increase.
All dimensions are taken over the rationals. No splitting hypotheses
for the two families together are needed.
-/
namespace Graviterra.LayerGrade
open Module Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

abbrev Space (V : Type*) [AddCommGroup V] [Module ℚ V] := Submodule ℚ V

def dim (P : Space V) : ℝ := finrank ℚ P

/-- The preimage of a cut in the quotient B / A, when A ≤ B. -/
def hull (A B P : Space V) := A ⊔ (B ⊓ P)

omit [FiniteDimensional ℚ V] in
theorem hull_mono (A B : Space V) {P Q : Space V} (h : P ≤ Q) :
    hull A B P ≤ hull A B Q :=
  sup_le_sup le_rfl (inf_le_inf le_rfl h)

theorem hull_dim (A B P : Space V) (h : A ≤ B) :
    dim (hull A B P) - dim A = dim (B ⊓ P) - dim (A ⊓ P) := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊓ P)
  rw [← inf_assoc, inf_of_le_left h] at e
  have f : dim (hull A B P) + dim (A ⊓ P) = dim A + dim (B ⊓ P) := by
    unfold dim hull
    exact_mod_cast e
  linarith

variable (C : ℕ → Space V) (n : ℕ)

/-- Pair counts of the graded cuts, written using preimages. -/
def profile (P Q : Space V) : ℝ :=
  ∑ k ∈ range n, (dim (hull (C k) (C (k+1)) P ⊓ hull (C k) (C (k+1)) Q) - dim (C k))

theorem diag (hc : Monotone C) (hb : C 0 = ⊥) (ht : C n = ⊤) (P : Space V) :
    profile C n P P = dim P := by
  unfold profile
  simp only [inf_idem]
  calc
    _ = ∑ k ∈ range n, (dim (C (k+1) ⊓ P) - dim (C k ⊓ P)) := by
      exact sum_congr rfl fun k _ => hull_dim _ _ _ (hc (Nat.le_succ k))
    _ = dim (C n ⊓ P) - dim (C 0 ⊓ P) := sum_range_sub (fun k => dim (C k ⊓ P)) n
    _ = dim P := by
      rw [ht, hb, top_inf_eq, bot_inf_eq]
      simp [dim]

theorem grow (hc : Monotone C) (hb : C 0 = ⊥) (ht : C n = ⊤) (P Q : Space V) :
    dim (P ⊓ Q) ≤ profile C n P Q := by
  rw [← diag C n hc hb ht (P ⊓ Q)]
  unfold profile
  apply sum_le_sum
  intro k _
  apply sub_le_sub_right
  rw [inf_idem]
  unfold dim
  apply Nat.cast_le.mpr
  exact Submodule.finrank_mono
    (le_inf (hull_mono _ _ inf_le_left) (hull_mono _ _ inf_le_right))

theorem same (hc : Monotone C) (hb : C 0 = ⊥) (ht : C n = ⊤)
    (P Q : Space V) (h : P ≤ Q ∨ Q ≤ P) :
    profile C n P Q = dim (P ⊓ Q) := by
  rcases h with h | h
  · rw [inf_of_le_left h, ← diag C n hc hb ht P]
    unfold profile
    exact sum_congr rfl fun k _ => by rw [inf_of_le_left (hull_mono _ _ h), inf_idem]
  · rw [inf_of_le_right h, ← diag C n hc hb ht Q]
    unfold profile
    exact sum_congr rfl fun k _ => by rw [inf_of_le_right (hull_mono _ _ h), inf_idem]

variable {ι : Type*} [Fintype ι]

/-- Squared score difference expanded into pairs of upper-cut indicators.
The two lists may be padded with zero increments to use the same index type. -/
def cost (count : Space V → Space V → ℝ) (U W : ι → Space V) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i * x j * count (U i) (U j) + y i * y j * count (W i) (W j)
    - 2 * x i * y j * count (U i) (W j))

theorem defect_le (hc : Monotone C) (hb : C 0 = ⊥) (ht : C n = ⊤)
    (U W : ι → Space V) (x y : ι → ℝ)
    (hu : ∀ i j, U i ≤ U j ∨ U j ≤ U i) (hw : ∀ i j, W i ≤ W j ∨ W j ≤ W i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    cost (profile C n) U W x y ≤ cost (fun P Q => dim (P ⊓ Q)) U W x y := by
  unfold cost
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [same C n hc hb ht _ _ (hu i j), same C n hc hb ht _ _ (hw i j)]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (grow C n hc hb ht (U i) (W j))
      (mul_nonneg (mul_nonneg zero_le_two (hx i)) (hy j))) _

#print axioms diag
#print axioms grow
#print axioms same
#print axioms defect_le
end
end Graviterra.LayerGrade
