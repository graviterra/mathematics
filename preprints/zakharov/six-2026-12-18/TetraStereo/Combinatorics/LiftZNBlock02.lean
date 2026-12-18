import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked8 : group8.all verify = true := by decide +kernel
assert_kernel_only checked8

theorem checked9 : group9.all verify = true := by decide +kernel
assert_kernel_only checked9

theorem checked10 : group10.all verify = true := by decide +kernel
assert_kernel_only checked10

theorem checked11 : group11.all verify = true := by decide +kernel
assert_kernel_only checked11

end Zakharov.Family.LiftZ.Nineteen
