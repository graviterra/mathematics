import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked16 : group16.all verify = true := by decide +kernel
assert_kernel_only checked16

theorem checked17 : group17.all verify = true := by decide +kernel
assert_kernel_only checked17

theorem checked18 : group18.all verify = true := by decide +kernel
assert_kernel_only checked18

theorem checked19 : group19.all verify = true := by decide +kernel
assert_kernel_only checked19

end Zakharov.Family.LiftZ.Nineteen
