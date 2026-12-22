import TetraStereo.Gaussian.MatrixSlotsGaussian
import TetraStereo.Gaussian.ShearDyadicOrbit

/-!
# Graviterra — the full reserve commutes with the shear function field

It suffices to check the shear and central constants. Cancellation of
denominators propagates commutation to every rational function. The
reserve therefore starts with all branches still available.
-/

noncomputable section
namespace Graviterra.MatrixSlots
open Hat Shear Gaussian ScalarTable

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

local notation "W" => V I u hu
local notation "H" => ambient (model I u hu)
variable {K : Type} [Field K]

structure Rational (ρ : RatFunc K →+* AddMonoid.End W) : Prop where
  faithful : Function.Injective ρ
  generator : ρ RatFunc.X = shear I u hu
  constants : ∀ a, Central H (ρ (RatFunc.C a))
  arithmetic : ∀ x, Arithmetic (ρ x)
  keeps : ∀ {J : Type} [Fintype J] (P : Set (J → W)),
    (ambient (model I u hu)).alg.has P →
    (∀ v ∈ P, shear I u hu ∘ v ∈ P) →
    ∀ z, ∀ v ∈ P, ρ z ∘ v ∈ P

variable {I u hu} {ρ : RatFunc K →+* AddMonoid.End W}
  (R : Rational I u hu ρ)
include R

theorem Rational.mask (m : MatrixSlots.Family) (z : RatFunc K) :
    operation I u hu m * ρ z = ρ z * operation I u hu m := by
  let T := operation I u hu m
  have c (a : K) : T * ρ (RatFunc.C a) = ρ (RatFunc.C a) * T :=
    AddMonoidHom.ext (full_center (A := T) (operation_graph I u hu m) _ (R.constants a))
  have x : T * ρ RatFunc.X = ρ RatFunc.X^(3^0) * T := by
    rw [R.generator,pow_zero,pow_one]
    exact operation_shear I u hu m
  have h := CubicFunction.transport ρ 0 T c x z
  rw [CubicFunction.variablePower_zero] at h
  exact h

theorem Rational.ready : Ready I u hu ρ (Function.Embedding.refl Branch) :=
  fun a k i j z => R.mask (code a k i j) z

variable [Module ℚ W]

theorem Rational.realizes : Realization I u hu ρ := by
  refine ⟨R.faithful,R.arithmetic,?_,?_,?_⟩
  · intro x J _ P hp
    exact R.keeps P (observed_in I u hu hp) (keep_shear u hu (codes I) hp) x
  · intro x
    rw [← R.generator,← map_mul,← map_mul,mul_comm]
  intro F J _ x hx
  have hp : (ambient (model I u hu)).alg.has (hat (frameCut F J u hu)) :=
    ⟨frameCut F J u hu,rfl⟩
  exact stable_fixed ρ hp (R.keeps _ hp
    (fun v hv => (fixed_frame_shear F J u hu).subset ⟨v,hv,rfl⟩)) x hx

def Rational.supply (R : Rational I u hu ρ) {L : Type} (b : L ↪ Branch) :
    ScalarAlgebraic.Supply ρ (ring I u hu) L :=
  MatrixSlots.supply I u hu ρ (Function.Embedding.refl Branch) R.ready (ring I u hu)
    (fun x => ⟨R.arithmetic x,R.realizes.preserves x,R.realizes.shear_commute x⟩)
    (fun a k i j => operation_mem I u hu (code a k i j)) b

theorem Rational.enough (L : Type) [Field L] [Algebra (RatFunc K) L]
    (hi : ∀ x : L, IsIntegral (RatFunc K) x) :
    Nonempty (ScalarAlgebraic.Supply ρ (ring I u hu) L) := by
  obtain ⟨b⟩ := branches ρ hi
  exact ⟨R.supply b⟩

theorem Rational.algebraic (L : Type) [Field L] [Algebra (RatFunc K) L]
    (hi : ∀ x : L, IsIntegral (RatFunc K) x) :
    ∃ g : L →+* AddMonoid.End W,
      Lift ρ g (Function.Embedding.refl Branch) ∧ Realization I u hu g :=
  prolong R.realizes R.ready hi

#print axioms Rational.mask
#print axioms Rational.ready
#print axioms Rational.realizes
#print axioms Rational.supply
#print axioms Rational.enough
#print axioms Rational.algebraic

end Graviterra.MatrixSlots
