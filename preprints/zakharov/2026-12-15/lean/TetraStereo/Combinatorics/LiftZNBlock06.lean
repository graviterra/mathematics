import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked24 : group24.all verify = true := by decide +kernel
assert_kernel_only checked24

theorem checked25 : group25.all verify = true := by decide +kernel
assert_kernel_only checked25

theorem checked26 : group26.all verify = true := by decide +kernel
assert_kernel_only checked26

theorem checked27 : group27.all verify = true := by decide +kernel
assert_kernel_only checked27

end Zakharov.Family.LiftZ.Nineteen
