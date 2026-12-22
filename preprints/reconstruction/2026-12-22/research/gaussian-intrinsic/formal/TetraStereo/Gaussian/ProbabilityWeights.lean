import TetraStereo.Gaussian.ScalarMixTripleAction
import TetraStereo.Gaussian.ScalarErrors

/-!
# Graviterra — weights of projected observations

Every finite experiment uses the same affine combination of the
identity, doubling and the shear. This predicate imposes only the
score equations. Bounds on the weights will follow from probes.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Hat Shear ScalarTable ScalarTerms

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop}

local notation "S" => gaussian I u hu

def Weighted (D : Old (Space S)) (a b : ℝ) (X : AddMonoid.End (Space S)) : Prop :=
  ∀ {J K L : Type} [Fintype J] [Fintype K] [Fintype L] {P : Set (J → Space S)},
    D.has P → ∀ (i o : K → J) (k : L → J),
      score (ranked S) P i o k X =
        a * score (ranked S) P i o k (AddMonoidHom.id (Space S)) +
        b * score (ranked S) P i o k (Gaussian.Cycle.twice (Space S)) +
        (1-a-b) * score (ranked S) P i o k (shear I u hu)

#print axioms Weighted

end Graviterra.ProbabilityMask
