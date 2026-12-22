import TetraStereo.Gaussian.ProbabilityMaskGaussian
import TetraStereo.Gaussian.ShearDyadicHomogeneity

/-!
# Graviterra — translation of the generic shear on every selected diagram

Each nonconstant rational function of the shear stays generic after restricting
to a selected family. Translation by the identity also preserves the prefix
symmetries used to mix operators on complementary regions.
-/

noncomputable section
namespace Graviterra.Gaussian
open Function Hat Shear ScalarTerms ScalarTable ScalarChain

private theorem plus_one_nonconstant :
    CubicFunction.Nonconstant (RatFunc.X + 1 : RatFunc Dyadic.Field2) := by
  intro c h
  have e : RatFunc.X = RatFunc.C (c-1) := by
    rw [map_sub,map_one]
    exact eq_sub_of_add_eq h
  rw [← RatFunc.algebraMap_X,← RatFunc.algebraMap_C] at e
  exact Polynomial.X_ne_C (c-1) (RatFunc.algebraMap_injective _ e)

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)] {D : Old (V I u hu)}

namespace Selection

variable (s : Selection D)
include s

theorem rational_admissible {z : RatFunc Dyadic.Field2} (hz : CubicFunction.Nonconstant z) :
    Admissible D (shearFunctions I u hu z) := by
  obtain ⟨g,hg,fix⟩ := (shearFunctions_like_shear I u hu hz).symm
  exact s.admissible_shear.of_embedding (shearFunctions_graph I u hu z)
    ⟨g,hg,fun {_} [_] {_} hp => fix (s.sub hp)⟩

theorem shift_admissible : Admissible D (shear I u hu + 1) := by
  simpa only [map_add,map_one,shearFunctions_X] using
    s.rational_admissible plus_one_nonconstant

theorem shift :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (shear I u hu + 1)) ∧
    Preserves D (shear I u hu + 1) ∧ Bijective (shear I u hu + 1) ∧
    ProbabilityMask.uniform (shear I u hu + 1) ∧
    Agrees (ranked (model I u hu)) D (shear I u hu + 1) (shear I u hu) := by
  have a := s.shift_admissible
  refine ⟨a.graph,a.keep,?_,fun f => (uniform_shear I u hu f).add_left (Commute.one_left _),
    ScalarChain.agrees s.ctx.inside s.closed a s.admissible_shear⟩
  have h : (RatFunc.X + 1 : RatFunc Dyadic.Field2) ≠ 0 := by
    simpa only [map_zero] using plus_one_nonconstant 0
  simpa only [map_add,map_one,shearFunctions_X] using shearFunctions_bijective I u hu _ h

#print axioms rational_admissible
#print axioms shift_admissible
#print axioms shift

end Selection
end Graviterra.Gaussian
end
