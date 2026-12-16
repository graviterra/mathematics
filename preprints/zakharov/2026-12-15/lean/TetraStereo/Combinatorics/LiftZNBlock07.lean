import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked28 : group28.all verify = true := by decide +kernel
assert_kernel_only checked28

theorem checked29 : group29.all verify = true := by decide +kernel
assert_kernel_only checked29

theorem checked30 : group30.all verify = true := by decide +kernel
assert_kernel_only checked30

theorem checked31 : group31.all verify = true := by decide +kernel
assert_kernel_only checked31

end Zakharov.Family.LiftZ.Nineteen
