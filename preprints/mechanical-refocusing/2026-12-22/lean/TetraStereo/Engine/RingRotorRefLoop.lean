import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBinary

/-!
# A single cycle with a distinguished edge and a disjoint edge
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ι] {J : ι → X →L[ℝ] Y} {a i : ι} {k : ι → ℝ} {T : X →L[ℝ] X}
    {W : Submodule ℝ X} {z : Y}


/-- A deformation supported on i, compensated by the anchor a. -/
structure Release (J : ι → X →L[ℝ] Y) (a i : ι) (z : Y) (x : X) : Prop where
  anchor : J a x = -z
  here : J i x = z
  rest : ∀ j, j ≠ i → j ≠ a → J j x = 0

/-- Closure, independent edge displacements after cutting a, and at
least one edge not incident with a. These hypotheses hold on simple
cycles of length at least four with arbitrary positive vertex masses. -/
structure SingleLoop (J : ι → X →L[ℝ] Y) (a : ι) : Prop where
  closes : ∀ x, ∑ i, J i x = 0
  release : ∀ i, i ≠ a → ∀ z, ∃ x, Release J a i z x
  disjoint : ∃ i, i ≠ a ∧ ∀ z, J a ((J i).adjoint z) = 0

theorem SingleLoop.anchor_injective (l : SingleLoop J a) (h : (J a).adjoint z = 0) :
    z = 0 := by
  obtain ⟨i,hi,_⟩ := l.disjoint
  obtain ⟨x,hx⟩ := l.release i hi z
  have he := ContinuousLinearMap.adjoint_inner_left (J a) x z
  rw [h,inner_zero_left,hx.anchor,inner_neg_right] at he
  exact inner_self_eq_zero.mp (neg_eq_zero.mp he.symm)

assert_kernel_only SingleLoop.anchor_injective

end TetraStereo.Engine.RingSaddle.Passage
end
