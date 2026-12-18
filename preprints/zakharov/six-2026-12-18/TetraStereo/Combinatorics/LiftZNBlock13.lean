import TetraStereo.Combinatorics.LiftZNGroups

namespace Zakharov.Family.LiftZ.Nineteen

set_option maxHeartbeats 18000000

theorem checked52 : group52.all verify = true := by decide +kernel
assert_kernel_only checked52

end Zakharov.Family.LiftZ.Nineteen
