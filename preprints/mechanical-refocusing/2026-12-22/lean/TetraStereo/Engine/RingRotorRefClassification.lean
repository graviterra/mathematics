import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGermResult
import TetraStereo.Engine.RingRotorRefPairSurvey

/-!
# The exact static comparison of two unknown simple interaction networks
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
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}


/-- On tested pairs this is the complete static invariant. Everything
here concerns the bond data and linear maps, including two subspaces.
There is no equality of nonlinear functions left to check. -/
def SameNetwork (I I' : Finset ι) (e f' : ι → Bond X Y)
    (H P : X →L[ℝ] X) (L : Set ℝ) :=
  let A := H + detector I e
  let B := P + detector I' f'
  let W := resonantSpace A (detector I e) L
  W = resonantSpace B (detector I' f') L ∧
    flipSpace A (detector I e) L = flipSpace B (detector I' f') L ∧
    SameActive I I' e f' ∧ ∀ x, A x - B x ∈ W

/-- One arbitrarily small germ at the coincident configuration, the
full survey and the static criterion are equivalent. -/
theorem PairTests.classification [Nontrivial Y] (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (ht : h ∈ closure L) (hn : h ≠ 0) :
    (SameGerm (mixed I e H) (mixed I' f' P) L L 0 ↔ SameNetwork I I' e f' H P L) ∧
    (observation (mixed I e H) L = observation (mixed I' f' P) L ↔
      SameNetwork I I' e f' H P L) := by
  have r := mixed_split I e H hh
  have s := mixed_split I' f' P hp
  have obs : observation (mixed I e H) L = observation (mixed I' f' P) L ↔
      SameNetwork I I' e f' H P L := by
    rw [r.spaces_iff s ht hn,SameNetwork]
    simp only [← p.recovers (H := H) (P := P) he hf]
    rfl
  refine ⟨?_,obs⟩
  rw [r.germ_static s (mixed_analytic _ _ _) (mixed_analytic _ _ _) zero_mixed zero_mixed ht hn,
    ← r.spectralData_iff s ht hn]
  exact obs

assert_kernel_only PairTests.classification

end TetraStereo.Engine.RingSaddle.Passage
end
