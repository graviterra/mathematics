import TetraStereo.Gaussian.ProbabilityPlaneKernel

/-!
# Graviterra — arbitrary projected observations on the four actions
-/

noncomputable section
namespace Graviterra.ProbabilityPlane
open Set Function Hat Shear Filter ScalarTable ScalarTerms ProbabilityMask ScalarChain
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {D : Old (Space (gaussian I u hu))}
  {U : AddMonoid.End (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "op" => MatrixSlots.operation I u hu
local notation "π₀" => proj I u hu

namespace Hypotheses
variable (h : Hypotheses D U) {s t : ℝ} {A B : Region}

variable (x : Point) {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → Space (gaussian I u hu))} (i o : K → J)
  (hp : (ambient (gaussian I u hu)).alg.has P) (d : stable I u hu P)

variable {L : Type} [Fintype L] (k : L → J)

include hp d in
theorem scores :
    score (ranked S) P i o k (h.initial x).val =
      x.a * score (ranked S) P i o k (1 : h.RingOf).val +
      x.b * score (ranked S) P i o k (1+1 : h.RingOf).val +
      (1-x.a-x.b)/2 * (score (ranked S) P i o k h.generator.val +
        score (ranked S) P i o k (h.generator+1).val) := by
  have g : stable I u hu (part (ScalarTable.select k) P) := by
    intro f v hv
    refine ⟨d f v hv.1,funext fun j => ?_⟩
    have e : v (k j) = 0 := congrFun hv.2 j
    change op f (v (k j)) = 0
    rw [e,AddMonoidHom.map_zero]
  have z := h.rank_formula x i o hp d
  have l := h.rank_formula x i o (part_has (select_has _ k) hp) g
  rw [ScalarIteration.projected i o k hp (h.initial x).property.1,
    ScalarIteration.projected i o k hp (1 : h.RingOf).property.1,
    ScalarIteration.projected i o k hp (1+1 : h.RingOf).property.1,
    ScalarIteration.projected i o k hp h.generator.property.1,
    ScalarIteration.projected i o k hp (h.generator+1).property.1,l] at z
  linarith only [z]

#print axioms scores

end Hypotheses
end Graviterra.ProbabilityPlane
end
