import Mathlib.Data.Real.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Tactic.Linarith

/-!
# A three-flag obstruction to a common set model

Only the lattice calculation and the measure obstruction are proved here.
The realization of the displayed rank and incidence hypotheses by particular
thresholds is a separate input.  The set model need only preserve seven
numbers: the three masses, three pair intersections and one union.
-/

namespace Gaussian.Obstruction
variable {L : Type*} [Lattice L] {d : L → ℝ} {H U V W : L} {p q b : ℝ}

/-- A pair spans H internally and its entire intersection belongs to H. -/
structure Splits (H U V : L) : Prop where
  span : (H ⊓ U) ⊔ (H ⊓ V) = H
  contains : U ⊓ V ≤ H

/-- The two pieces of H meet in the original pair intersection. -/
lemma Splits.sum (s : Splits H U V)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y) :
    d (H ⊓ U) + d (H ⊓ V) = d H + d (U ⊓ V) := by
  have hm : (H ⊓ U) ⊓ (H ⊓ V) = U ⊓ V := by
    apply le_antisymm
    · exact inf_le_inf inf_le_right inf_le_right
    · exact le_inf (le_inf s.contains inf_le_left) (le_inf s.contains inf_le_right)
  rw [← modular, s.span, hm]

/-- Three pair equations determine all three intersection ranks. -/
theorem intersection_ranks
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (hH : d H = q) (uv : Splits H U V) (uw : Splits H U W) (vw : Splits H V W)
    (buv : d (U ⊓ V) = b) (buw : d (U ⊓ W) = b) (bvw : d (V ⊓ W) = b) :
    d (H ⊓ U) = (q + b) / 2 ∧ d (H ⊓ V) = (q + b) / 2 ∧
      d (H ⊓ W) = (q + b) / 2 := by
  have h₁ := uv.sum modular
  have h₂ := uw.sum modular
  have h₃ := vw.sum modular
  rw [hH, buv] at h₁
  rw [hH, buw] at h₂
  rw [hH, bvw] at h₃
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Adjoining each flag to a lattice element above H costs at most its
rank outside H. No simultaneous splitting of the flags is needed. -/
theorem rank_bound (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (hH : d H = q) (hU : d U = p) (hV : d V = p) (hW : d W = p)
    (hu : d (H ⊓ U) = (q + b) / 2) (hv : d (H ⊓ V) = (q + b) / 2)
    (hw : d (H ⊓ W) = (q + b) / 2) (gap : 3 * b < q) :
    d (U ⊔ V ⊔ W) - 3 * p + 3 * b ≤ (3 * b - q) / 2 ∧ (3 * b - q) / 2 < 0 := by
  have step (A X : L) (ha : H ≤ A) : d (A ⊔ X) + d (H ⊓ X) ≤ d A + d X := by
    rw [← modular A X]
    exact add_le_add le_rfl (mono (inf_le_inf ha le_rfl))
  have h₁ := step H U le_rfl
  have h₂ := step (H ⊔ U) V le_sup_left
  have h₃ := step (H ⊔ U ⊔ V) W (le_sup_left.trans le_sup_left)
  have h₄ := mono (show U ⊔ V ⊔ W ≤ H ⊔ U ⊔ V ⊔ W from
    sup_le_sup (sup_le_sup le_sup_right le_rfl) le_rfl)
  exact ⟨by linarith, by linarith⟩

variable {Ω : Type*} {μ : Set Ω → ℝ}

/-- A real-valued finitely additive set function is modular. -/
theorem modular_of_additive
    (add : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) (A B : Set Ω) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B := by
  have h₁ := add A (B \ A) Set.disjoint_sdiff_right
  have h₂ := add (B \ A) (B ∩ A) (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right)
  rw [Set.union_diff_self] at h₁
  rw [Set.diff_union_inter, Set.inter_comm B A] at h₂
  linarith

/-- The seven numbers fix the triple intersection by distributivity of sets. -/
theorem triple_mass
    (modular : ∀ A B, μ (A ∪ B) + μ (A ∩ B) = μ A + μ B) (A B C : Set Ω) :
    μ (A ∪ B ∪ C) - (μ A + μ B + μ C) + (μ (A ∩ B) + μ (A ∩ C) + μ (B ∩ C)) =
      μ (A ∩ B ∩ C) := by
  have h₁ := modular A B
  have h₂ := modular (A ∪ B) C
  have h₃ := modular (A ∩ C) (B ∩ C)
  rw [Set.union_inter_distrib_right] at h₂
  have he : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩⟩
  rw [he] at h₃
  linarith

/-- Matching the first six masses forces a strictly larger union.
This estimate uses the three intersection ranks directly. -/
theorem union_gap (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (hH : d H = q) (hU : d U = p) (hV : d V = p) (hW : d W = p)
    (hu : d (H ⊓ U) = (q + b) / 2) (hv : d (H ⊓ V) = (q + b) / 2)
    (hw : d (H ⊓ W) = (q + b) / 2) (gap : 3 * b < q)
    (measure : Monotone μ) (add : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    {A B C : Set Ω} (ha : μ A = p) (hb : μ B = p) (hc : μ C = p)
    (hab : μ (A ∩ B) = b) (hac : μ (A ∩ C) = b) (hbc : μ (B ∩ C) = b) :
    0 < (q - 3 * b) / 2 ∧ (q - 3 * b) / 2 ≤ μ (A ∪ B ∪ C) - d (U ⊔ V ⊔ W) := by
  obtain ⟨bound, neg⟩ := rank_bound mono modular hH hU hV hW hu hv hw gap
  have he := add ∅ ∅ (by simp)
  rw [Set.empty_union] at he
  have h := triple_mass (modular_of_additive add) A B C
  rw [ha, hb, hc, hab, hac, hbc] at h
  refine ⟨by linarith only [neg], ?_⟩
  linarith only [bound, he, h, measure (Set.empty_subset (A ∩ B ∩ C))]

/-- No normalization of the full sample space or countable additivity is needed. -/
theorem no_set_model (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (hH : d H = q) (hU : d U = p) (hV : d V = p) (hW : d W = p)
    (uv : Splits H U V) (uw : Splits H U W) (vw : Splits H V W)
    (buv : d (U ⊓ V) = b) (buw : d (U ⊓ W) = b) (bvw : d (V ⊓ W) = b)
    (gap : 3 * b < q) (measure : Monotone μ)
    (add : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) :
    ¬ ∃ A B C : Set Ω, μ A = p ∧ μ B = p ∧ μ C = p ∧
      μ (A ∩ B) = b ∧ μ (A ∩ C) = b ∧ μ (B ∩ C) = b ∧ μ (A ∪ B ∪ C) = d (U ⊔ V ⊔ W) := by
  obtain ⟨hu, hv, hw⟩ := intersection_ranks modular hH uv uw vw buv buw bvw
  rintro ⟨A, B, C, ha, hb, hc, hab, hac, hbc, hall⟩
  obtain ⟨pos, bound⟩ :=
    union_gap mono modular hH hU hV hW hu hv hw gap measure add ha hb hc hab hac hbc
  linarith only [pos, bound, hall]

#print axioms intersection_ranks
#print axioms rank_bound
#print axioms modular_of_additive
#print axioms triple_mass
#print axioms union_gap
#print axioms no_set_model

end Gaussian.Obstruction
