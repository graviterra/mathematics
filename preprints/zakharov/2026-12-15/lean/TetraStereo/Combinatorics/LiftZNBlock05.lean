import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked20 : group20.all verify = true := by decide +kernel
assert_kernel_only checked20

theorem checked21 : group21.all verify = true := by decide +kernel
assert_kernel_only checked21

theorem checked22 : group22.all verify = true := by decide +kernel
assert_kernel_only checked22

theorem checked23 : group23.all verify = true := by decide +kernel
assert_kernel_only checked23

end Zakharov.Family.LiftZ.Nineteen
