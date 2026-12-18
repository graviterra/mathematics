import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked36 : group36.all verify = true := by decide +kernel
assert_kernel_only checked36

theorem checked37 : group37.all verify = true := by decide +kernel
assert_kernel_only checked37

theorem checked38 : group38.all verify = true := by decide +kernel
assert_kernel_only checked38

theorem checked39 : group39.all verify = true := by decide +kernel
assert_kernel_only checked39

end Zakharov.Family.LiftZ.Nineteen
