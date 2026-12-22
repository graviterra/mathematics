import TetraStereo.Gaussian.ScalarNegativePressure
import TetraStereo.Gaussian.ScalarNegativeScores

/-!
# Graviterra — failure of the readout coefficient for downward variation

Two old unary tests on five Gaussian copies suffice. At price four
the score falls by one, the input rank is at most two and the unary
history curve is at most nine fifths. The readout has arity one.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V Five u hu
local notation "S" => model Five u hu
local notation "P" => experimentSet u hu

theorem strict [Module ℚ W] :
    rank (select source '' P) +
      Fintype.card Unit * History.curve (tests u hu).completed (candidate u hu) 4 <
    4 * (score (ranked S) P source target out (shear Five u hu) -
      score (ranked S) P source target out (candidate u hu)) := by
  rw [Fintype.card_unit,Nat.cast_one,one_mul,reference_score,loss]
  linarith only [ceiling u hu,input u hu]

def Violates (R : Hat.System) [Module ℚ (Space R)] :=
  ∃ (D : Old (Space R)) (U X : Space R →+ Space R) (A : Set (Slots → Space R)),
    InAmbient (ambient R) D ∧ ScalarGenerated.Closed (ambient R) D ∧
    WithLinear D ℚ ∧ Admissible D U ∧
    (ambient R).alg.has (ScalarTerms.graph X) ∧ Preserves D X ∧ D.has A ∧
    rank (select source '' A) + Fintype.card Unit * History.curve D X 4 <
      4 * (score (ranked R) A source target out U - score (ranked R) A source target out X)

theorem violates [Module ℚ W] : Violates S :=
  ⟨(tests u hu).completed,shear Five u hu,candidate u hu,P,(tests u hu).inside,
    (tests u hu).closed,(tests u hu).linear,generic u hu,candidate_graph u hu,
    candidate_keeps u hu,experiment_old u hu,strict u hu⟩

theorem counterexample : ∃ (R : Hat.System) (m : Module ℚ (Space R)), @Violates R m := by
  let v := Ultrafilter.of (Filter.atTop : Filter ℕ)
  have hv : (v : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  letI := scalars Five v hv
  exact ⟨model Five v hv,scalars Five v hv,violates v hv⟩

#print axioms strict
#print axioms violates
#print axioms counterexample

end Graviterra.Gaussian.Cycle.Fork
end
