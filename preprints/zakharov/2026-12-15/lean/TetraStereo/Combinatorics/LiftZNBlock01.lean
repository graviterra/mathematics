import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked4 : group4.all verify = true := by decide +kernel
assert_kernel_only checked4

theorem checked5 : group5.all verify = true := by decide +kernel
assert_kernel_only checked5

theorem checked6 : group6.all verify = true := by decide +kernel
assert_kernel_only checked6

theorem checked7 : group7.all verify = true := by decide +kernel
assert_kernel_only checked7

end Zakharov.Family.LiftZ.Nineteen
