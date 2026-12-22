import TetraStereo.Gaussian.ProbabilityMaskVisible
import TetraStereo.Gaussian.ProbabilityMaskBand
import TetraStereo.Gaussian.ScalarRealWindow

/-!
# Graviterra — an exactly parametrized family of Gaussian experiments

For every parameter in [5/12,1/2] the family gives the same integer
samples, the indicated prediction rate, and an explicit real degree law.
All the old tests and all their ranks stay fixed.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain ScalarIteration
  RealDegree.Bracket ScalarIteration.History
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a : ℝ} {A B : Region}
  {U : AddMonoid.End (Space (gaussian I u hu))}
  [Module ℚ (Space (gaussian I u hu))] {D : Old (Space (gaussian I u hu))}
  (hd : InAmbient (ambient (gaussian I u hu)) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient (gaussian I u hu)) D)
  (keep : ∀ f, Preserves D (MatrixSlots.operation I u hu f))
  (gen : Admissible D U) (z : uniform U)
local notation "S" => gaussian I u hu

structure Realization (D : Old (Space S)) (a : ℝ) (X : AddMonoid.End (Space S)) : Prop where
  bij : Bijective X
  graph : (ambient S).alg.has (ScalarTerms.graph X)
  preserves : Preserves D X
  grid_eq : potential D X = grid
  curve_eq : curve D X = family a
  rate_eq : ScalarIteration.rate D X = a

include hd l cl keep gen z

theorem parametric (b : Bijective U) (m : a ∈ rangeA) (d : Partition A B a (5/6-a)) :
    Realization D a (action A B U) := by
  have ex := experiment hd l keep gen z d
  have pr : Preserves D (action A B U) := preserving hd keep gen A B
  have eq : curve D (action A B U) = family a := ex.real_curve hd cl l pr
  refine ⟨invertible l keep z d b,ex.evaluated,pr,?_,eq,?_⟩
  · funext n
    rw [← History.integer hd cl ex.evaluated pr l,eq]
    exact RealDegree.Bracket.integer m n
  exact (ex.real_rate hd cl l pr).trans (max_eq_left (by linarith only [m.1]))

theorem attainable (b : Bijective U) (m : a ∈ rangeA) :
    ∃ X, Realization D a X := by
  obtain ⟨A,B,d⟩ := realize (show 0 ≤ a by linarith only [m.1])
    (show 0 ≤ 5/6-a by linarith only [m.2]) (by linarith only)
  exact ⟨_,parametric hd l cl keep gen z b m d⟩

#print axioms parametric
#print axioms attainable

end Graviterra.ProbabilityMask
end
