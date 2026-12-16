import TetraStereo.Combinatorics.SpatTwelveCheck

namespace Zakharov.Family.SpatialLift.Twelve
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

theorem pass19 : fast (0,1,1,0,0,0,0) := by decide +kernel

theorem pass20 : fast (0,2,0,0,0,0,0) := by decide +kernel

theorem pass21 : fast (1,0,0,0,0,0,1) := by decide +kernel

theorem pass22 : fast (1,0,0,0,0,1,0) := by decide +kernel

end Zakharov.Family.SpatialLift.Twelve
