import TetraStereo.Combinatorics.LiftZNDigit0
import TetraStereo.Combinatorics.LiftZNDigit1
import TetraStereo.Combinatorics.LiftZNDigit2
import TetraStereo.Combinatorics.LiftZNDigit3

namespace Zakharov.Family.LiftZ.Nineteen

theorem allPairs : patterns.flatten.all testPair = true := by
  simp only [patterns,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    digit0,digit1,digit2,digit3,digit4,digit5,digit6,digit7,digit8,digit9,Bool.and_true]

assert_kernel_only allPairs
end Zakharov.Family.LiftZ.Nineteen
