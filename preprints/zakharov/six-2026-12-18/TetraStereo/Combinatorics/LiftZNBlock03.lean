import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked12 : group12.all verify = true := by decide +kernel
assert_kernel_only checked12

theorem checked13 : group13.all verify = true := by decide +kernel
assert_kernel_only checked13

theorem checked14 : group14.all verify = true := by decide +kernel
assert_kernel_only checked14

theorem checked15 : group15.all verify = true := by decide +kernel
assert_kernel_only checked15

end Zakharov.Family.LiftZ.Nineteen
