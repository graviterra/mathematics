import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteMoment
import TetraStereo.Engine.RingRotorRefRouteParity

/-!
# Exact spring ranges at one position

The two moment tests characterize the entire vector discrepancy,
including both sign blocks at once. All feasible changes can be
implemented with the reference bonds by varying only the symmetric
background. The equalities also cover zero-dimensional blocks.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Endpoint Refocus
open scoped InnerProductSpace Topology

namespace SpringRange
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P S D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h t k j : ℝ} {x y z d : X} {E : Submodule ℝ X} {b : Bool}

/-- Necessity allows different split data. Sufficiency changes only the
linear force, retaining the original detector and nonlinear residual. -/
theorem split_iff (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0) (x d : X) :
    (∃ G V P S, Split G V P S ∧ observation F L = observation G L ∧ F x-G x = d) ↔
      test A T L (spectrum L) x d := by
  constructor
  · rintro ⟨G,V,P,S,s,he,rfl⟩
    exact necessary r s hl hn he x
  · intro ht
    obtain ⟨D,hd,he,eq⟩ := sufficient r hl hn ht
    exact ⟨_,_,_,_,add_split r hd,he,by rwa [sub_add_cancel_left]⟩

theorem split_grid (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hw : resonantSpace A T L ≠ ⊥) :
    ∃ τ, 0 < τ ∧ grid L τ ∧ ∀ x d : X,
      (∃ G V P S, Split G V P S ∧ observation F L = observation G L ∧ F x-G x = d) ↔
      test A T L (lattice τ) x d := by
  obtain ⟨τ,hp,g⟩ := positive_grid hl hn hw
  exact ⟨τ,hp,g,fun x d => by rw [← spectrum_eq g hp]; exact split_iff r hl hn x d⟩

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] (I : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X)

/-- Keeping all the nonlinear bonds fixed attains the full range. -/
theorem mixed_iff (hh : H.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0) (x d : X) :
    (∃ K : X →L[ℝ] X, K.toLinearMap.IsSymmetric ∧
      observation (mixed I e H) L = observation (mixed I e K) L ∧
      mixed I e H x - mixed I e K x = d) ↔
    test (H + detector I e) (detector I e) L (spectrum L) x d := by
  have r := mixed_split I e H hh
  constructor
  · rintro ⟨K,hk,he,rfl⟩
    exact necessary r (mixed_split I e K hk) hl hn he x
  · intro ht
    obtain ⟨D,hd,he,eq⟩ := sufficient r hl hn ht
    have law : mixed I e (H+D) = fun z => mixed I e H z + D z := by
      funext z
      rw [mixed,mixed,ContinuousLinearMap.add_apply,add_right_comm]
    exact ⟨H+D,hh.add hd,by rwa [law],by rwa [law,sub_add_cancel_left]⟩

theorem mixed_grid (hh : H.toLinearMap.IsSymmetric) (hl : h ∈ L) (hn : h ≠ 0)
    (hw : resonantSpace (H + detector I e) (detector I e) L ≠ ⊥) :
    ∃ τ, 0 < τ ∧ grid L τ ∧ ∀ x d : X,
    (∃ K : X →L[ℝ] X, K.toLinearMap.IsSymmetric ∧
      observation (mixed I e H) L = observation (mixed I e K) L ∧
      mixed I e H x - mixed I e K x = d) ↔
    test (H + detector I e) (detector I e) L (lattice τ) x d := by
  obtain ⟨τ,hp,g⟩ := positive_grid hl hn hw
  exact ⟨τ,hp,g,fun x d => by rw [← spectrum_eq g hp]; exact mixed_iff I e H hh hl hn x d⟩

assert_kernel_only split_iff
assert_kernel_only split_grid
assert_kernel_only mixed_iff
assert_kernel_only mixed_grid

end SpringRange

end TetraStereo.Engine.RingSaddle.Passage
end
