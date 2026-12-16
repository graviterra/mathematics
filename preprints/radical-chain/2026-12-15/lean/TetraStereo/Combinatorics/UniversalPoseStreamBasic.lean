import TetraStereo.Combinatorics.UniversalPoseBasic
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-! # Deletion test interface for the finite pose stream

A test decides whether the remaining three inputs force the first at
every threshold and every orientation. Repeated arguments are allowed.
-/
namespace TetraStereo.Combinatorics.Universal.Pose.Stream
open HexagonStrip HexagonCage.Runtime
open scoped InnerProductSpace

variable {A : Type}

abbrev Test (A : Type) := A → A → A → A → Meter Bool

def Correct (a : A → V) (r : A → Fin 4 → V) (test : Test A) : Prop :=
  ∀ x y z w, (test x y z w).out = true ↔
    ∀ (t : ℝ) (m : V), Fits (a y) (r y) t m → Fits (a z) (r z) t m →
      Fits (a w) (r w) t m → Fits (a x) (r x) t m

def Fixed (test : Test A) (c : ℕ) : Prop :=
  ∀ x y z w, (test x y z w).steps = c

def Transverse (a : A → V) (r : A → Fin 4 → V) (x : A) : Prop :=
  ∀ i, ⟪a x,r x i⟫_ℝ = 0

def Holds (a : A → V) (r : A → Fin 4 → V) (xs : List A) (t : ℝ) (m : V) : Prop :=
  ∀ x ∈ xs, Fits (a x) (r x) t m

end TetraStereo.Combinatorics.Universal.Pose.Stream
