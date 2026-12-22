import TetraStereo.Gaussian.MatrixCutsUniform
import TetraStereo.Gaussian.MatrixCuts

/-!
# Graviterra — a reduced product of matrix rings preserving every old label

Each element has an arithmetic graph and preserves the completed
diagram. At finite depth this gives a simultaneous estimate over
all matrices for each fixed representative of any old label.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Hat Filter ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop)

theorem product_graph (M : Matrices) :
    (ambient (Gaussian.model I u hu)).alg.has (ScalarTerms.graph (productAction I u hu M)) :=
  has_graph _ (systemAction I u hu M)

theorem product_preserves [Module ℚ (Gaussian.V I u hu)] (M : Matrices) :
    Preserves (Gaussian.observed I u hu) (productAction I u hu M) :=
  preserve_matrix I u hu (fun n => stageAction (room n) (M n)) fun n h => stage_matrix h (M n)

variable {J : Type} [Fintype J]

theorem uniform [Module ℚ (Gaussian.V I u hu)] (P : Label (gaussian I u hu) J)
    (hp : (Gaussian.observed I u hu).has (hat P)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in along (gaussian I u hu),
      ∀ M, |leak I u hu P n M| < ε :=
  (uniform_iff I u hu P).mp fun M => product_preserves I u hu M hp

#print axioms product_graph
#print axioms product_preserves
#print axioms uniform

end Graviterra.MatrixCuts
