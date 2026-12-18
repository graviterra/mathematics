import TetraStereo.Combinatorics.SpatTwelveCheck

namespace Zakharov.Family.SpatialLift.Twelve
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

theorem pass23 : fast (1,0,0,0,1,0,0) := by decide +kernel

theorem pass24 : fast (1,0,0,1,0,0,0) := by decide +kernel

theorem pass25 : fast (1,0,1,0,0,0,0) := by decide +kernel

theorem pass26 : fast (1,1,0,0,0,0,0) := by decide +kernel

theorem pass27 : fast (2,0,0,0,0,0,0) := by decide +kernel

end Zakharov.Family.SpatialLift.Twelve
