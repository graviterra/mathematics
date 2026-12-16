import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked44 : group44.all verify = true := by decide +kernel
assert_kernel_only checked44

theorem checked45 : group45.all verify = true := by decide +kernel
assert_kernel_only checked45

theorem checked46 : group46.all verify = true := by decide +kernel
assert_kernel_only checked46

theorem checked47 : group47.all verify = true := by decide +kernel
assert_kernel_only checked47

end Zakharov.Family.LiftZ.Nineteen
