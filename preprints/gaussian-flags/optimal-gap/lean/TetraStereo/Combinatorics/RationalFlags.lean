import TetraStereo.Combinatorics.SignedFrames
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Rational flags and their scalar extensions. Every display uses the same
ambient linear equivalence. No continuity of rank is required. -/
namespace Graviterra.RationalFlags
open Module SignedRank Spectator SignedFrames
open scoped TensorProduct
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (e : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] E)

def up (U : Submodule ℚ V) := (U.baseChange ℝ).map e.toLinearMap

include e in
theorem dim : finrank ℝ E = finrank ℚ V := by
  rw [← e.finrank_eq,finrank_baseChange]

theorem mono : Monotone (up e) := by
  intro U W h
  apply Submodule.map_mono
  rw [Submodule.baseChange_eq_span,Submodule.baseChange_eq_span]
  exact Submodule.span_mono (Submodule.map_mono h)

theorem size (U : Submodule ℚ V) : finrank ℝ (up e U) = finrank ℚ U := by
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have h : Function.Injective (U.subtype.baseChange ℝ) := by
    apply LinearMap.injective_of_comp_eq_id _ (g.baseChange ℝ)
    rw [← LinearMap.baseChange_comp,hg,LinearMap.baseChange_id]
  unfold up
  rw [e.finrank_map_eq,Submodule.baseChange,LinearMap.finrank_range_of_inj h,finrank_baseChange]

theorem join (U W : Submodule ℚ V) : up e (U ⊔ W) = up e U ⊔ up e W := by
  unfold up
  rw [← Submodule.map_sup]
  congr 1
  rw [← Submodule.span_eq U,← Submodule.span_eq W, ← Submodule.span_union,
    Submodule.baseChange_span,Set.image_union,Submodule.span_union,
    Submodule.baseChange_span,Submodule.baseChange_span]

variable [FiniteDimensional ℚ V] [FiniteDimensional ℝ E]
theorem meet (U W : Submodule ℚ V) :
    finrank ℝ ↥(up e U ⊓ up e W) = finrank ℚ ↥(U ⊓ W) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (up e U) (up e W)
  rw [← join,size,size,size] at h
  exact Nat.add_left_cancel (h.trans (Submodule.finrank_sup_add_finrank_inf_eq U W).symm)

structure QFlag (V : Type*) [AddCommGroup V] [Module ℚ V] where
  levels : ℕ
  offset : ℝ
  w : Fin levels → ℝ
  U : Fin levels → Submodule ℚ V
  pos : ∀ i, 0 < w i
  hu : Monotone U

def extend (p : QFlag V) : Flag E :=
  ⟨p.levels,p.offset,p.w,fun i => up e (p.U i),fun i => (p.pos i).le,(mono e).comp p.hu⟩

def innerQ (p q : QFlag V) : ℝ :=
  p.offset * (q.offset * finrank ℚ V) + p.offset * (∑ j, q.w j * finrank ℚ (q.U j)) +
    (q.offset * (∑ i, p.w i * finrank ℚ (p.U i)) +
      ∑ i, ∑ j, p.w i * (q.w j * finrank ℚ ↥(p.U i ⊓ q.U j)))

def costQ (p q : QFlag V) := innerQ p p + innerQ q q - 2 * innerQ p q

theorem pairing_eq (p q : QFlag V) : pair (extend e p) (extend e q) = innerQ p q := by
  simp only [pair,TraceCut.joint,extend,dim e,size,meet,innerQ]

theorem cost_eq (p q : QFlag V) : dist2 (extend e p) (extend e q) = costQ p q := by
  simp only [dist2,pairing_eq,costQ]

variable {ι : Type*} [DecidableEq ι] {b : Basis ι ℚ V} {p : QFlag V} {x : ι → ℝ}

structure QShows (b : Basis ι ℚ V) (p : QFlag V) (x : ι → ℝ) where
  cut : Fin p.levels → Finset ι
  spans : ∀ i, p.U i = Submodule.span ℚ (b '' (cut i : Set ι))
  score : ∀ r, x r = p.offset + ∑ i, p.w i * (if r ∈ cut i then 1 else 0)

def transport (a : QShows b p x) :
    Shows ((b.baseChange ℝ).map e) (extend e p) x where
  cut := a.cut
  score := a.score
  spans := by
    intro i
    change up e (p.U i) = _
    rw [a.spans,up,Submodule.baseChange_span,Submodule.map_span,Set.image_image,Set.image_image]
    simp only [Basis.map_apply,Basis.baseChange_apply]
    rfl

#print axioms size
#print axioms join
#print axioms meet
#print axioms cost_eq
#print axioms transport
end
end Graviterra.RationalFlags
