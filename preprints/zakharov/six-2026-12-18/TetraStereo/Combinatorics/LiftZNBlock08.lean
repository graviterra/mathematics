import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked32 : group32.all verify = true := by decide +kernel
assert_kernel_only checked32

theorem checked33 : group33.all verify = true := by decide +kernel
assert_kernel_only checked33

theorem checked34 : group34.all verify = true := by decide +kernel
assert_kernel_only checked34

theorem checked35 : group35.all verify = true := by decide +kernel
assert_kernel_only checked35

end Zakharov.Family.LiftZ.Nineteen
