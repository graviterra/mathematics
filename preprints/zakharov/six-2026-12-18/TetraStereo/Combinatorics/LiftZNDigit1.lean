import TetraStereo.Combinatorics.LiftZNMatrix
namespace Zakharov.Family.LiftZ.Nineteen
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
theorem digit1 : patterns1.all testPair = true := by decide +kernel
assert_kernel_only digit1

theorem digit2 : patterns2.all testPair = true := by decide +kernel
assert_kernel_only digit2

theorem digit3 : patterns3.all testPair = true := by decide +kernel
assert_kernel_only digit3
end Zakharov.Family.LiftZ.Nineteen
