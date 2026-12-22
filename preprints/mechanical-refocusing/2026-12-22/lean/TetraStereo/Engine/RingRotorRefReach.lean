import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusLinks
import TetraStereo.Engine.RingRotorAsymptoteNetwork
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A pair of trips transfers a velocity increment to a position increment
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


/-- One step joins two destinations of a common source.
We do not need the same velocity on successive legs. -/
inductive Route {Y : Type} (R : Y → Y → Prop) (x : Y) : ℕ → Y → Prop
  | stay : Route R x 0 x
  | via {n : ℕ} {y z w : Y} : Route R x n y → R z y → R z w → Route R x (n+1) w

/-- All destinations in a neighborhood admit a uniformly short route.
The bound counts pairs of edges. -/
def Reaches {Y : Type} [TopologicalSpace Y] (R : Y → Y → Prop) (x : Y) (k : ℕ) :=
  ∃ n ≤ k, ∀ᶠ y in 𝓝 x, Route R x n y

def verticalBlock (hc : Complete F) (h : ℝ) (z : X × X) : X →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ X X).comp
    ((Census.jacobian hc z h).comp (ContinuousLinearMap.inr ℝ X X))

/-- First variation reciprocity holds even at a conjugate point. -/
theorem reciprocity (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (h : ℝ) (z : X × X) (d p : X) :
    ⟪verticalBlock hc h (rev (hc.atTime h z)) p,d⟫_ℝ =
      ⟪verticalBlock hc h z d,p⟫_ℝ := by
  have H := (Census.symplectic hc hd hu h).form (rev (hc.atTime h z))
    (rev (Census.jacobian hc z h (0,d))) (0,p)
  have he := Census.reversed_variation hc hd z (0,d) h
  unfold Census.jacobian at H he
  rw [he] at H
  simpa [omega,rev,verticalBlock,Census.jacobian] using H

/-- The launch direction and velocity are chosen separately at every
test. Only the reversed launch must have an open patch of permitted trips. -/
def Spans (hc : Complete F) (h : ℝ) (R : X → X → Prop) (x : X) :=
  ∀ d : X, d ≠ 0 → ∃ p : X, verticalBlock hc h (x,p) d ≠ 0 ∧
    ∀ᶠ z in 𝓝 (rev (hc.atTime h (x,p))), R z.1 (hc.atTime h z).1

assert_kernel_only reciprocity

end TetraStereo.Engine.RingSaddle.Passage
end
