import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked40 : group40.all verify = true := by decide +kernel
assert_kernel_only checked40

theorem checked41 : group41.all verify = true := by decide +kernel
assert_kernel_only checked41

theorem checked42 : group42.all verify = true := by decide +kernel
assert_kernel_only checked42

theorem checked43 : group43.all verify = true := by decide +kernel
assert_kernel_only checked43

end Zakharov.Family.LiftZ.Nineteen
