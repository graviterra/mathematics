import TetraStereo.Combinatorics.LiftZNMatrix
namespace Zakharov.Family.LiftZ.Nineteen
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
theorem digit4 : patterns4.all testPair = true := by decide +kernel
assert_kernel_only digit4

theorem digit5 : patterns5.all testPair = true := by decide +kernel
assert_kernel_only digit5

theorem digit6 : patterns6.all testPair = true := by decide +kernel
assert_kernel_only digit6
end Zakharov.Family.LiftZ.Nineteen
