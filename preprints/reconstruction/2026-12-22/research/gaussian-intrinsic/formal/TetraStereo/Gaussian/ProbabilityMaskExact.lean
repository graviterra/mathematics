import TetraStereo.Gaussian.ProbabilityMaskRange

/-!
# Graviterra — sharp identified sets for one common integer profile

For a fixed system, the same family realizes the full rate interval
and every individual value in the sharp observation band. This is a
pointwise assertion about the band. An arbitrary function between its
boundaries need not be a realizable profile.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat ScalarTable ScalarTerms ScalarChain ScalarIteration
  ScalarIteration.History

variable {S : Hat.System} {D : Old (Space S)} {U : AddMonoid.End (Space S)}

def Eligible (D : Old (Space S)) (X : AddMonoid.End (Space S)) : Prop :=
  Bijective X ∧ (ambient S).alg.has (ScalarTerms.graph X) ∧ Preserves D X ∧
    potential D X = RealDegree.Bracket.grid

structure Fits (D : Old (Space S)) (a : ℝ) (X : AddMonoid.End (Space S)) : Prop where
  fits : Eligible D X
  exact_rate : rate D X = a
  curve_eq : curve D X = RealDegree.Bracket.family a

structure Exact (D : Old (Space S)) : Prop where
  whole : ∀ a ∈ RealDegree.Bracket.rangeA, ∃ X, Fits D a X
  rates : ∀ a, (∃ X, Eligible D X ∧ rate D X = a) ↔ a ∈ RealDegree.Bracket.rangeA
  readings : ∀ q y, (∃ X, Eligible D X ∧ curve D X q = y) ↔
    y ∈ Icc (RealDegree.Bracket.low q) (RealDegree.Bracket.high q)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (gen : Admissible D U)
include hd l cl gen

theorem exact_of_family (h : ∀ a ∈ RealDegree.Bracket.rangeA, ∃ X, Fits D a X) :
    Exact D := by
  refine ⟨h,?_,?_⟩
  · intro a
    constructor
    · rintro ⟨X,⟨_,hx,p,e⟩,rfl⟩
      exact (bracket hd cl l hx p gen e).1
    intro e
    obtain ⟨X,hX⟩ := h a e
    exact ⟨X,hX.fits,hX.exact_rate⟩
  intro q y
  constructor
  · rintro ⟨X,⟨_,hx,p,e⟩,rfl⟩
    exact (bracket hd cl l hx p gen e).2 q
  intro e
  obtain ⟨a,ha,t⟩ := RealDegree.Bracket.through e.1 e.2
  obtain ⟨X,hX⟩ := h a ha
  exact ⟨X,hX.fits,(congrFun hX.curve_eq q).trans t⟩

#print axioms exact_of_family

end Graviterra.ProbabilityMask
end
