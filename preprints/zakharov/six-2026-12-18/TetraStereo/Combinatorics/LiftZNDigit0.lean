import TetraStereo.Combinatorics.LiftZNMatrix
namespace Zakharov.Family.LiftZ.Nineteen
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
theorem digit0 : patterns0.all testPair = true := by decide +kernel
assert_kernel_only digit0
end Zakharov.Family.LiftZ.Nineteen
