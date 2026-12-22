import TetraStereo.Gaussian.MatrixSlotsDyadic
import TetraStereo.Gaussian.ShearDyadicUniversal

/-!
# Graviterra — arbitrary arithmetic central coefficients

The coefficient field need not be countable, dyadic, or explicitly
presented by stage operators. Its given action and the original shear
are fixed in a representation of their algebraic closure. This action
commutes with every arithmetic central map, including maps outside
the specified coefficient field.
-/

noncomputable section
namespace Graviterra.MatrixSlots
open Hat Shear Gaussian ScalarTable

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop}
local notation "W" => V I u hu
local notation "H" => ambient (model I u hu)

variable [Module ℚ W] {K : Type} [Field K]
  (f : K →+* AddMonoid.End W)
  (hf : ∀ a, Central H (f a))

include hf

theorem of_central {ρ : RatFunc K →+* AddMonoid.End W}
    (R : CentralExtension I u hu f ρ) : Rational I u hu ρ := by
  refine ⟨R.faithful,R.generator,?_,R.family.has,?_⟩
  · intro a
    rw [R.constants]
    exact hf a
  intro J _ P hp h z v hv
  by_cases hz : z = 0
  · rw [hz,_root_.map_zero]
    exact (ambient (model I u hu)).zero hp
  obtain ⟨Q,rfl⟩ := hp
  exact (R.fixed Q h z hz).subset ⟨v,hv,rfl⟩

theorem over_center (L : Type) [Field L] [Algebra (RatFunc K) L]
    [Algebra.IsAlgebraic (RatFunc K) L] :
    ∃ (ρ : RatFunc K →+* AddMonoid.End W) (g : L →+* AddMonoid.End W),
      CentralExtension I u hu f ρ ∧ Lift ρ g (Function.Embedding.refl Branch) ∧
      Realization I u hu g ∧
      g (algebraMap (RatFunc K) L RatFunc.X) = shear I u hu ∧
      ∀ a : K, g (algebraMap (RatFunc K) L (RatFunc.C a)) = f a := by
  obtain ⟨ρ,R⟩ := over_every_central_field I u hu f hf
  obtain ⟨g,A,G⟩ := (of_central f hf R).algebraic L fun x => Algebra.IsIntegral.isIntegral x
  exact ⟨ρ,g,R,A,G,(A.extends_base _).trans R.generator,
    fun a => (A.extends_base _).trans (R.constants a)⟩

theorem algebraic_closure :
    ∃ g : AlgebraicClosure (RatFunc K) →+* AddMonoid.End W,
      Realization I u hu g ∧ Ready I u hu g (side true) ∧
      g (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) = shear I u hu ∧
      ∀ a : K, g (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) (RatFunc.C a)) = f a := by
  obtain ⟨_,g,_,A,G,hx,hc⟩ := over_center f hf (AlgebraicClosure (RatFunc K))
  exact ⟨g,G,A.spare,hx,hc⟩

#print axioms of_central
#print axioms over_center
#print axioms algebraic_closure

end Graviterra.MatrixSlots
