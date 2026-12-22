import TetraStereo.Gaussian.ProbabilityMaskExact
import TetraStereo.Gaussian.MatrixSlotsFirst
import TetraStereo.Gaussian.MatrixSlotsSymmetry
import TetraStereo.Gaussian.MatrixCuts
import TetraStereo.Gaussian.ScalarLocalSelected
import TetraStereo.Gaussian.ScalarIntrinsic

/-!
# Graviterra — the sharp uncertainty interval on the original Gaussian vectors

The prefix operations preserve every selected old label, even if the
diagram includes every component selector and every adapted basis.
The actual shear supplies the third action. No new copies are added.
-/

noncomputable section
namespace Graviterra.Gaussian
open Set Function Hat Shear ScalarTerms ScalarTable ProbabilityMask
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)] {D : Old (V I u hu)}

theorem maximal_selection (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) [Module ℚ (V I u hu)] :
    Selection (observed I u hu) :=
  ⟨fun {_} [_] {_} hp => hp,(contains_observed I u hu).linear,
    (contains_observed I u hu).rankClosed⟩

theorem uniform_shear (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) : ProbabilityMask.uniform (shear I u hu) :=
  fun f => (MatrixSlots.operation_shear I u hu f).symm

namespace Selection

variable (s : Selection D)
include s

theorem keep_prefix (f : MatrixSlots.Family) : Preserves D (MatrixSlots.operation I u hu f) :=
  fun {_} [_] {_} hp => MatrixCuts.preserve I u hu (MatrixSlots.single f)
    (MatrixSlots.first_single f) (s.sub hp)

theorem family {A B : Region} {a : ℝ} (ha : a ∈ RealDegree.Bracket.rangeA)
    (d : Partition A B a (5/6-a)) :
    ProbabilityMask.Fits D a (ProbabilityMask.action A B (shear I u hu)) := by
  have h := parametric s.ctx.inside s.linear s.closed s.keep_prefix s.admissible_shear
    (uniform_shear I u hu) (shear_bijective I u hu) ha d
  exact ⟨⟨h.bij,h.graph,h.preserves,h.grid_eq⟩,h.rate_eq,h.curve_eq⟩

theorem interval : ProbabilityMask.Exact D := by
  apply exact_of_family s.ctx.inside s.linear s.closed s.admissible_shear
  intro a ha
  obtain ⟨A,B,d⟩ := ProbabilityMask.realize (show 0 ≤ a by linarith only [ha.1])
    (show 0 ≤ 5/6-a by linarith only [ha.2]) (by linarith only)
  exact ⟨_,s.family ha d⟩

end Selection

namespace Seven
variable (u hu)

theorem rates :
    letI := scalars Γ u hu
    ProbabilityMask.Exact (observed Γ u hu) := by
  letI := scalars Γ u hu
  exact (maximal_selection Γ u hu).interval

#print axioms maximal_selection
#print axioms uniform_shear
#print axioms Selection.keep_prefix
#print axioms Selection.family
#print axioms Selection.interval
#print axioms rates

end Seven
end Graviterra.Gaussian
end
