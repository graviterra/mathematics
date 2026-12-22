import TetraStereo.Gaussian.ScalarPolarityObserved
import TetraStereo.Gaussian.ScalarNegativeEnvelope

/-!
# Graviterra — equality of row and column laws on a self-dual diagram

For a perfect polarity preserving the diagram in both directions the
row curve of an operator is the column curve of its adjoint. In particular
self-adjoint central actions have one common law. No self-adjointness
of the avoiding reference operator is needed in the score inequality.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Hat ScalarTerms ScalarTable ScalarIteration ScalarIteration.Negative ScalarChain

section

variable {S : Hat.System} [Module ℚ (Space S)] {G : Type} [AddCommGroup G]
  {b : Space S →+ Space S →+ G} {D : Old (Space S)}
  {X Y : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (hb : Perfect b) (hc : Perfect b.flip)
  (r : Reflect b D D) (s : Reflect b.flip D D)
  (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (h : Adjoint b X Y)

include hd cl l hx keep hb hc r s hy h

theorem adjoint_law : rowCurve D X = History.curve D Y := by
  rw [row_eq_opposite hd cl l hx keep hb hc hy h]
  let E := opposite hd hb hc l
  have he : InAmbient (ambient S) E := inside hd hb hc l
  have ce : ScalarGenerated.Closed (ambient S) E := ScalarIteration.Negative.closed hd hb hc l cl
  have ky : Preserves D Y := ScalarIteration.Negative.preserve hd hb hc s h keep
  have ke : Preserves E Y := ScalarIteration.Negative.preserve he hb hc (backward hd hb hc l) h keep
  funext x
  rcases le_total x 1 with a|a
  · rw [History.vanish he ce ke x a,History.vanish hd cl ky x a]
  obtain ⟨n,t,ht,rfl⟩ := History.split_length a
  have eq (P : Set (Index (n+1) Unit → Space S)) : E.has P ↔ D.has P := by
    constructor
    · intro hp
      obtain ⟨A,ha,rfl⟩ := ScalarIteration.Negative.witness hp
      exact r ha
    intro hp
    rw [← double hc hb (hd hp)]
    exact forward hd hb hc l (s hp)
  apply le_antisymm
  · apply (History.upper_iff he ce hy ke ht).mpr
    intro P hp
    exact History.test_le hd cl hy ky ht ((eq P).mp hp)
  apply (History.upper_iff hd cl hy ky ht).mpr
  intro P hp
  exact History.test_le he ce hy ke ht ((eq P).mpr hp)

end

#print axioms adjoint_law

end Graviterra.Gaussian.Polarity
end
