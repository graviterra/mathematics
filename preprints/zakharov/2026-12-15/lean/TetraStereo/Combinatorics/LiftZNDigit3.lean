import TetraStereo.Combinatorics.LiftZNMatrix
namespace Zakharov.Family.LiftZ.Nineteen
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
theorem digit7 : patterns7.all testPair = true := by decide +kernel
assert_kernel_only digit7

theorem digit8 : patterns8.all testPair = true := by decide +kernel
assert_kernel_only digit8

theorem digit9 : patterns9.all testPair = true := by decide +kernel
assert_kernel_only digit9
end Zakharov.Family.LiftZ.Nineteen
