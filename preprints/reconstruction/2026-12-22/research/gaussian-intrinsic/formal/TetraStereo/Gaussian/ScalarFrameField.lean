import TetraStereo.Gaussian.ScalarFrameMarked

/-!
# Graviterra — all rational functions are fixed by one embedding

A homomorphism fixing a field and one transcendental element fixes
every rational function evaluated there, in an arbitrary ring. This
applies simultaneously over all compatible central field actions.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable Reconstruction Polynomial
open scoped nonZeroDivisors

variable {K : Type} [Field K]

theorem rational_fixed {A : Type} [Ring A] (ρ : RatFunc K →+* A) (Φ : A →+* A)
    (hc : ∀ c, Φ (ρ (RatFunc.C c)) = ρ (RatFunc.C c))
    (hx : Φ (ρ RatFunc.X) = ρ RatFunc.X) (z : RatFunc K) :
    Φ (ρ z) = ρ z := by
  let i := algebraMap K[X] (RatFunc K)
  have poly (p : K[X]) : Φ (ρ (i p)) = ρ (i p) := by
    induction p using Polynomial.induction_on with
    | C a => exact hc a
    | add p q h k => rw [map_add,map_add,map_add,h,k]
    | monomial n a h =>
      have e : i X = RatFunc.X := RatFunc.algebraMap_X
      rw [pow_succ,← mul_assoc,map_mul i _ X,map_mul,map_mul,h,e,hx]
  obtain ⟨⟨p,q⟩,e⟩ := IsLocalization.surj K[X]⁰ z
  change z * i q.val = i p at e
  have hq : i q.val ≠ 0 := fun hz => mem_nonZeroDivisors_iff_ne_zero.mp q.property
    (RatFunc.algebraMap_injective K (hz.trans (_root_.map_zero i).symm))
  apply (IsUnit.map ρ hq.isUnit).mul_right_cancel
  calc
    Φ (ρ z) * ρ (i q.val) = Φ (ρ z * ρ (i q.val)) := by rw [map_mul,poly]
    _ = ρ z * ρ (i q.val) := by rw [← map_mul,e,poly]

def linearize (S : Hat.System) [Module ℚ (Space S)] :
    AddMonoid.End (Space S) →+* Module.End ℚ (Space S) where
  toFun := asLinear
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

namespace Marked
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {D E : Old (V I u hu)} {s : Selection D} {b : Selection E}
  {Φ : Module.End ℚ (V I u hu) →+* Module.End ℚ (V I u hu)} (p : Marked s b Φ)

include p

theorem rational (ρ : RatFunc K →+* AddMonoid.End (V I u hu))
    (hc : ∀ c, Central (ambient (model I u hu)) (ρ (RatFunc.C c)))
    (hx : ρ RatFunc.X = Shear.shear I u hu) (z : RatFunc K) :
    Φ (asLinear (ρ z)) = asLinear (ρ z) := by
  refine rational_fixed ((linearize _).comp ρ) Φ
    (fun a => p.center (asLinear (ρ (RatFunc.C a))) (hc a)) ?_ z
  change Φ (asLinear (ρ RatFunc.X)) = asLinear (ρ RatFunc.X)
  rw [hx,p.shear]

theorem dyadic (z : RatFunc Dyadic.Field2) :
    Φ (asLinear (shearFunctions I u hu z)) = asLinear (shearFunctions I u hu z) := by
  apply p.rational _ _ (shearFunctions_X I u hu)
  intro c
  rw [shearFunctions_C]
  exact central_ordinary I u hu c

#print axioms rational_fixed
#print axioms linearize
#print axioms rational
#print axioms dyadic

end Marked
end Graviterra.Gaussian.Fold
end
