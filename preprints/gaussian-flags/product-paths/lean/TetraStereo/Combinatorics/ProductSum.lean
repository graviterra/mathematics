import TetraStereo.Combinatorics.SampleMean

/-! # Unnormalized sums of finitely many sample readings

Keep the order and parentheses of the grid sum. The recursion uses
the existing two-input evaluation and its passage theorem, so it also
covers repetitions and overlapping placements.
-/
namespace Graviterra.LossGrid
open Passage GridMetric SignedSelection
noncomputable section
variable {S : SignedSelection.Rules} (h : Output S) {ι : Type} (F : ι → Sample h)
local notation "E" => realized S
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

def sampleSum : List ι → Sample h
  | [] => evaluate .zero
  | i :: l => evaluate (.add (.read (F i)) (.read (sampleSum l)))

theorem sampleSum_stage (l : List ι) (k : ℕ) :
    (sampleSum h F l).atStage k = iter (fun i => (F i).atStage k) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (plus (E) ((F i).atStage k)) ih

theorem sampleSum_read (l : List ι) :
    readout (sampleSum h F l) = Sample.sumList (G) (fun i => readout (F i)) l := by
  induction l with
  | nil => exact read_evaluate .zero
  | cons i l ih =>
    rw [sampleSum,read_evaluate,Formula.run,Formula.run,Formula.run,ih]
    rfl

#print axioms sampleSum
#print axioms sampleSum_stage
#print axioms sampleSum_read
end
end Graviterra.LossGrid
