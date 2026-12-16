import TetraStereo.Combinatorics.UniversalTwistCenter
import TetraStereo.Combinatorics.UniversalTwistCompile
import TetraStereo.Combinatorics.UniversalHingeSpatial

/-! # A fitted plane orientation shared by a family of poses

The plane normal is a unit vector in a common frame. The bond line can
translate or turn. Each axis has its own origin and contains no information
about the translation between different poses.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip Twist
open scoped InnerProductSpace

def Fits (a : V) (r : Fin 4 → V) (t : ℝ) (m : V) : Prop :=
  a ≠ 0 ∧ ⟪a,m⟫_ℝ = 0 ∧ ‖m‖^2 = 1 ∧
  ∀ i, 0 < ⟪m,r i⟫_ℝ ∧ t * ‖r i‖^2 ≤ ⟪m,r i⟫_ℝ^2

variable {P : Type}

def Common (a : P → V) (r : P → Fin 4 → V) (t : ℝ) :=
  ∃ m : V, ∀ p, Fits (a p) (r p) t m

def PairwiseFit (a : P → V) (r : P → Fin 4 → V) (t : ℝ) :=
  ∀ p q, ∃ m : V, Fits (a p) (r p) t m ∧ Fits (a q) (r q) t m

def TripleFit (a : P → V) (r : P → Fin 4 → V) (t : ℝ) :=
  ∀ p q u, ∃ m : V, Fits (a p) (r p) t m ∧ Fits (a q) (r q) t m ∧ Fits (a u) (r u) t m

end TetraStereo.Combinatorics.Universal.Pose
