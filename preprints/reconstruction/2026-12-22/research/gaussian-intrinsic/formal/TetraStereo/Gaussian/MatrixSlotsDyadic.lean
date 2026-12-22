import TetraStereo.Gaussian.MatrixSlotsRational
import TetraStereo.Gaussian.ShearDyadicGaussian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Graviterra — an algebraic closure on the same arithmetic space

The original dyadic rational functions of the all-slot shear extend
to their algebraic closure on the original arithmetic space. This
includes the prescribed shear and every original dyadic constant.
-/

noncomputable section
namespace Graviterra.MatrixSlots
open Hat Shear Gaussian

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V I u hu
local notation "R" => RatFunc Dyadic.Field2
local notation "B" => shearFunctions I u hu

theorem concrete : Rational I u hu B := by
  refine ⟨shearFunctions_injective I u hu,shearFunctions_X I u hu,?_,
    shearFunctions_graph I u hu,fun {_} [_] => shearFunctions_keep I u hu⟩
  intro c
  rw [shearFunctions_C]
  exact ⟨Dyadic.arithmetic (dyadic I u hu) c,
    fun _ h => Dyadic.ordinary_central (dyadic I u hu) c h⟩

variable [Module ℚ W]

theorem dyadic_extension (L : Type) [Field L] [Algebra R L] [Algebra.IsAlgebraic R L] :
    ∃ g : L →+* AddMonoid.End W,
      Lift B g (Function.Embedding.refl Branch) ∧ Realization I u hu g :=
  (concrete I u hu).algebraic L (fun x => Algebra.IsIntegral.isIntegral x)

theorem dyadic_closure :
    ∃ g : AlgebraicClosure R →+* AddMonoid.End W,
      Lift B g (Function.Embedding.refl Branch) ∧ Realization I u hu g ∧
      g (algebraMap R (AlgebraicClosure R) RatFunc.X) = shear I u hu ∧
      ∀ a : Dyadic.Field2, g (algebraMap R (AlgebraicClosure R) (RatFunc.C a)) = action I u hu a := by
  obtain ⟨g,A,G⟩ := dyadic_extension I u hu (AlgebraicClosure R)
  refine ⟨g,A,G,?_,?_⟩
  · rw [A.extends_base,shearFunctions_X]
  intro a
  rw [A.extends_base,shearFunctions_C]

#print axioms concrete
#print axioms dyadic_extension
#print axioms dyadic_closure

end Graviterra.MatrixSlots
