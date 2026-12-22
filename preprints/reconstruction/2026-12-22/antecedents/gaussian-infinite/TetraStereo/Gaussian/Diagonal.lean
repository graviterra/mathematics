import TetraStereo.Gaussian.Nested

/-!
# The diagonal of the nested law

In coordinates given by two independent standard normals, the full score
is their average. Exchange of the coordinates determines the mass on the
diagonal of a nested pair. This suffices to bound a triple join in any
lattice with a monotone modular rank.
-/

noncomputable section
open MeasureTheory Set
namespace Gaussian
open Tail

variable {L : Type*} [Lattice L] {d : L → ℝ} {U V W H : ℝ → L} {B : Bell}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- The same two cuts as in `Nested`, now expressed using the two
independent coordinates before taking their average. -/
structure Average (ν : Measure ℝ) (d : L → ℝ) (U H : ℝ → L) : Prop where
  full : ∀ a, d (H a) = (ν.prod ν).real {z : ℝ × ℝ | 2*a ≤ z.1 + z.2}
  joint : ∀ a b, d (U a ⊓ H b) =
    (ν.prod ν).real {z : ℝ × ℝ | a ≤ z.1 ∧ 2*b ≤ z.1 + z.2}

/-- On the average event, at least one coordinate exceeds or equals the
threshold. The two possible choices have equal mass, and their overlap
is the entire upper square. No boundary correction is needed. -/
theorem Average.diagonal (g : Average ν d U H)
    (right : ∀ x, ν.real (Ici x) = upper x) (a : ℝ) :
    2 * d (U a ⊓ H a) = d (H a) + upper a ^ 2 := by
  let S := {z : ℝ × ℝ | a ≤ z.1 ∧ 2*a ≤ z.1 + z.2}
  let T := Prod.swap ⁻¹' S
  have hs : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
  have he : (ν.prod ν).real T = (ν.prod ν).real S := by
    unfold T Measure.real
    rw [← Measure.map_apply measurable_swap hs, Measure.prod_swap]
  have hu : S ∪ T = {z : ℝ × ℝ | 2*a ≤ z.1 + z.2} := by
    ext z
    change ((a ≤ z.1 ∧ 2*a ≤ z.1 + z.2) ∨ (a ≤ z.2 ∧ 2*a ≤ z.2 + z.1)) ↔ _
    rw [add_comm z.2 z.1]
    constructor
    · exact fun h => h.elim And.right And.right
    · intro h
      change 2*a ≤ z.1 + z.2 at h
      by_cases hx : a ≤ z.1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨by linarith, h⟩
  have hi : S ∩ T = Ici a ×ˢ Ici a := by
    ext z
    change ((a ≤ z.1 ∧ 2*a ≤ z.1 + z.2) ∧ (a ≤ z.2 ∧ 2*a ≤ z.2 + z.1)) ↔
      a ≤ z.1 ∧ a ≤ z.2
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun ⟨hx, hy⟩ =>
      ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩⟩
  have h := measureReal_union_add_inter' (μ := ν.prod ν) (t := T) hs
  rw [hu, hi, he, measureReal_prod_prod, right, ← sq, ← two_mul] at h
  rw [g.joint, g.full]
  exact h.symm

namespace Diagonal
variable (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (right : ∀ x, ν.real (Ici x) = upper x)
    (nu : Nested B d U H) (nv : Nested B d V H) (nw : Nested B d W H)
    (gu : Average ν d U H) (gv : Average ν d V H) (gw : Average ν d W H)
include mono modular right nu nv nw gu gv gw

/-- Adjoin the three cuts to H. Each costs at most the rank it has
outside H. Even the pair intersection ranks are unnecessary here. -/
theorem bound (a : ℝ) :
    2 * d (U a ⊔ V a ⊔ W a) ≤ 3 * (2 * upper a - upper a ^ 2) - common a := by
  have step (A X : L) (ha : H a ≤ A) : d (A ⊔ X) + d (X ⊓ H a) ≤ d A + d X := by
    rw [← modular A X, inf_comm X (H a)]
    exact add_le_add le_rfl (mono (inf_le_inf ha le_rfl))
  have h₁ := step (H a) (U a) le_rfl
  have h₂ := step (H a ⊔ U a) (V a) le_sup_left
  have h₃ := step (H a ⊔ U a ⊔ V a) (W a) (le_sup_left.trans le_sup_left)
  have h₄ := mono (show U a ⊔ V a ⊔ W a ≤ H a ⊔ U a ⊔ V a ⊔ W a from
    sup_le_sup (sup_le_sup le_sup_right le_rfl) le_rfl)
  linarith only [h₁, h₂, h₃, h₄, nu.full a, nu.unit a, nv.unit a, nw.unit a,
    gu.diagonal right a, gv.diagonal right a, gw.diagonal right a]

/-- Any three measurable events matching the single and pair ranks have
strictly greater union mass than the triple rank at every threshold ≥ 2. -/
theorem three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 2 ≤ a)
    (uv : d (U a ⊓ V a) = upper a ^ 2) (uw : d (U a ⊓ W a) = upper a ^ 2)
    (vw : d (V a ⊓ W a) = upper a ^ 2)
    {E F G : Set Ω} (hf : MeasurableSet F) (hg : MeasurableSet G)
    (u : μ.real E = d (U a)) (v : μ.real F = d (V a)) (w : μ.real G = d (W a))
    (ef : μ.real (E ∩ F) = d (U a ⊓ V a)) (eg : μ.real (E ∩ G) = d (U a ⊓ W a))
    (fg : μ.real (F ∩ G) = d (V a ⊓ W a)) :
    0 < (common a - 3 * upper a ^ 2) / 2 ∧
      (common a - 3 * upper a ^ 2) / 2 ≤ μ.real (E ∪ F ∪ G) - d (U a ⊔ V a ⊔ W a) := by
  have h₁ := measureReal_union_add_inter (μ := μ) (s := E) hf
  have h₂ := measureReal_union_add_inter (μ := μ) (s := E ∪ F) hg
  rw [union_inter_distrib_right] at h₂
  have h₃ := measureReal_union_le (μ := μ) (E ∩ G) (F ∩ G)
  refine ⟨by linarith only [gap_at ha], ?_⟩
  linarith only [h₁, h₂, h₃, u, v, w, ef, eg, fg, uv, uw, vw,
    nu.unit a, nv.unit a, nw.unit a, bound mono modular right nu nv nw gu gv gw a]

#print axioms Average.diagonal
#print axioms bound
#print axioms three
end Diagonal
end Gaussian
