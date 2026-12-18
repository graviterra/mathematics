import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked0 : group0.all verify = true := by decide +kernel
assert_kernel_only checked0

theorem checked1 : group1.all verify = true := by decide +kernel
assert_kernel_only checked1

theorem checked2 : group2.all verify = true := by decide +kernel
assert_kernel_only checked2

theorem checked3 : group3.all verify = true := by decide +kernel
assert_kernel_only checked3

end Zakharov.Family.LiftZ.Nineteen
