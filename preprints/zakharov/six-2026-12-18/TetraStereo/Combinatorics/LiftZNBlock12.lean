import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked48 : group48.all verify = true := by decide +kernel
assert_kernel_only checked48

theorem checked49 : group49.all verify = true := by decide +kernel
assert_kernel_only checked49

theorem checked50 : group50.all verify = true := by decide +kernel
assert_kernel_only checked50

theorem checked51 : group51.all verify = true := by decide +kernel
assert_kernel_only checked51

end Zakharov.Family.LiftZ.Nineteen
