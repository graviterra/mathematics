import TetraStereo.Gaussian.Normal
import Mathlib.MeasureTheory.Measure.Prod

/-! Coordinate expressions of (O2) on the nested indicator pair given by
one word and the full two-word report. With independent half-variance M,V
the two scores are M-V and M. The elementary estimates below are conclusions. -/
noncomputable section
open MeasureTheory Set Real
namespace Gaussian
open Tail

structure Bell where
  μ : Measure ℝ
  prob : IsProbabilityMeasure μ
  diffuse : NoAtoms μ
  right : ∀ x, μ.real (Ici x) = common x
  left : ∀ x, μ.real (Iio x) = common (-x)

attribute [instance] Bell.prob Bell.diffuse

def X (a : ℝ) : Set (ℝ × ℝ) := {z | a ≤ z.1 - z.2}
def M (a : ℝ) : Set (ℝ × ℝ) := {z | a ≤ z.1}

variable {L : Type*} [Lattice L] {d : L → ℝ} {U H : ℝ → L} {B : Bell}

/-- The two marginals and upper rectangles in the orthogonal coordinates
M,V of the nested chain in (O2). The marginal of M−V has variance one. -/
structure Nested (B : Bell) (d : L → ℝ) (U H : ℝ → L) : Prop where
  unit : ∀ a, d (U a) = upper a
  full : ∀ h, d (H h) = common h
  fst : ∀ a, d (U a) = (B.μ.prod B.μ).real (X a)
  joint : ∀ a h, d (U a ⊓ H h) = (B.μ.prod B.μ).real (X a ∩ M h)

namespace Nested

theorem outside (g : Nested B d U H) (a h : ℝ) :
    d (U a) - d (U a ⊓ H h) =
      (B.μ.prod B.μ).real {z : ℝ × ℝ | a ≤ z.1 - z.2 ∧ z.1 < h} := by
  have hm : MeasurableSet (M h) := measurable_fst measurableSet_Ici
  have t := measureReal_diff_add_inter (μ := B.μ.prod B.μ) (s := X a) hm
  have e : X a \ M h = {z : ℝ × ℝ | a ≤ z.1 - z.2 ∧ z.1 < h} := by
    ext z; simp [X,M]
  rw [← e, g.fst, g.joint]
  linarith

theorem escape (g : Nested B d U H) (a h : ℝ) :
    d (U a) - d (U a ⊓ H h) ≤ common (a-h) := by
  rw [g.outside]
  have sub : {z : ℝ × ℝ | a ≤ z.1 - z.2 ∧ z.1 < h} ⊆ univ ×ˢ Iio (h-a) := by
    rintro z ⟨hu,hv⟩
    exact ⟨mem_univ _,show z.2 < h-a by linarith⟩
  apply (measureReal_mono (μ := B.μ.prod B.μ) sub).trans
  rw [measureReal_prod_prod, probReal_univ, one_mul, B.left, neg_sub]

#print axioms escape
end Nested
end Gaussian
