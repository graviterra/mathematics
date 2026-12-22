import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionResult
import TetraStereo.Engine.RingRotorRefExchangeSharp

/-!
# Sharpness at degree seven in the position component itself
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t : ℝ} {hc : Complete F} {hg : Complete G}
  {x y p d : X} {z : X × X} {n : ℕ}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X}

namespace MassCycle.Square.Exchange
open Real Refocus
open scoped InnerProductSpace
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x y p : Positions 4 Y} {i c : ZMod 4}


variable [Nontrivial Y]

theorem position_iff (c d : ZMod 4) :
    observation (force (Y := Y) c) {2*π} = observation (force d) {2*π} ↔
    SamePositions (posMap (spec (Y := Y) c) (2*π)) (posMap (spec d) (2*π)) := by
  have hz : (0 : Positions 4 Y →L[ℝ] Positions 4 Y).toLinearMap.IsSymmetric :=
    fun x y => by change ⟪(0 : Positions 4 Y),y⟫_ℝ = ⟪x,0⟫_ℝ; simp
  have hp : (0:ℝ) < 2*π := by positivity
  have h := (tested Y).positions (I := Finset.univ) (I' := Finset.univ)
    (e := spring c) (f' := spring d) (fun _ => rfl) (fun _ => rfl)
    hz hz (mem_singleton _) hp.ne'
  simp only [mem_singleton_iff,forall_eq,abs_of_pos hp] at h
  generalize spec (Y := Y) c = cs
  generalize spec (Y := Y) d = ds
  revert cs ds
  rw [representation,representation]
  exact fun _ _ => h

/-- The two labelled position jets, even after dropping every mixed
entry with more than three velocity slots, still separate at order seven. -/
theorem position_sharp :
    MatchAt 6 (posMap (spec (Y := Y) 1) (2*π)) (posMap (spec (-1)) (2*π)) ∧
    ¬ SamePositions (posMap (spec (Y := Y) 1) (2*π)) (posMap (spec (-1)) (2*π)) ∧
    iteratedFDeriv ℝ 7 (posMap (spec (Y := Y) 1) (2*π)) 0 ≠
      iteratedFDeriv ℝ 7 (posMap (spec (-1)) (2*π)) 0 := by
  have hj : MatchAt 6 ((spec (Y := Y) 1).atTime (2*π)) ((spec (-1)).atTime (2*π)) :=
    six 1
  have hp := hj.posMap (analytic _) (analytic _)
  have ne := mt (position_iff (Y := Y) 1 (-1)).mpr distinct
  refine ⟨hp,ne,?_⟩
  intro e
  apply ne
  apply MatchAt.positions _ (posMap_analytic _ (analytic _) _).contDiff
    (posMap_analytic _ (analytic _) _).contDiff
  intro i hi
  rcases hi.eq_or_lt with h|h
  · exact h.symm ▸ e
  · exact hp i (by omega)

end MassCycle.Square.Exchange

assert_kernel_only MassCycle.Square.Exchange.position_iff
assert_kernel_only MassCycle.Square.Exchange.position_sharp

end TetraStereo.Engine.RingSaddle.Passage
end
