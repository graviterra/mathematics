import TetraStereo.Gaussian.ScalarPolaritySelectors
import TetraStereo.Gaussian.ScalarNegativeOpposite

/-!
# Graviterra — polarity on both observed diagrams

Use the opposite closed rational diagram to propagate the finite
generator computations. This proves closure in every arity with or
without naming frame selectors.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Shear Hat ScalarTerms ScalarTable ScalarIteration.Negative

variable (I : Type) [Fintype I] [Nonempty I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V I u hu)]

section
variable {I} {D : Old (V I u hu)} (hd : InAmbient (ambient (model I u hu)) D)
  (c : Contains u hu D)

abbrev other :=
  opposite hd (perfect I u hu) (reverse_perfect I u hu) c.linear

theorem into_other {J : Type} [Fintype J] {P : Set (J → V I u hu)}
    (hp : Named P) (h : D.has (perp (form I u hu) P)) :
    (other u hu hd c).has P := by
  rw [← double (reverse_perfect I u hu) (perfect I u hu) hp]
  apply forward hd (perfect I u hu) (reverse_perfect I u hu) c.linear
  rw [polar]
  exact h

theorem contains_other : Contains u hu (other u hu hd c) where
  linear := ScalarIteration.Negative.linear hd (perfect I u hu) (reverse_perfect I u hu) c.linear
  rankClosed := ScalarIteration.Negative.closed hd (perfect I u hu) (reverse_perfect I u hu) c.linear c.rankClosed
  scores B p := into_other u hu hd c ⟨_,rfl⟩ (old_polar_test u hu B p c)

theorem from_other {J : Type} [Fintype J] {P : Set (J → V I u hu)}
    (h : (other u hu hd c).has P) : D.has (perp (form I u hu) P) := by
  rw [← polar]
  exact backward hd (perfect I u hu) (reverse_perfect I u hu) c.linear h

end

theorem bare_reflect : Reflect (form I u hu) (bare I u hu) (bare I u hu) := by
  intro J _ P hp
  have hd : InAmbient (ambient (model I u hu)) (bare I u hu) := bare_inside u hu (I := I)
  have c := contains_bare I u hu
  exact from_other u hu hd c (hp _ (contains_other u hu hd c))

theorem observed_reflect : Reflect (form I u hu) (observed I u hu) (observed I u hu) := by
  intro J _ P hp
  have hd : InAmbient (ambient (model I u hu)) (observed I u hu) :=
    ScalarGenerated.incl (data u hu (codes I))
  have c := contains_observed I u hu
  have d := contains_other u hu hd c
  apply from_other u hu hd c
  refine ScalarGenerated.least (data u hu (codes I)) d.rankClosed d.linear ?_ hp
  rintro (a|e)
  · exact d.scores (prototype a.1) (fun _ => Shear.rational ∘ a.2)
  exact into_other u hu hd c (has_graph _ (frameStage u hu e)) (old_polar_frame u hu e)

#print axioms into_other
#print axioms contains_other
#print axioms from_other
#print axioms bare_reflect
#print axioms observed_reflect

end Graviterra.Gaussian.Polarity
end
