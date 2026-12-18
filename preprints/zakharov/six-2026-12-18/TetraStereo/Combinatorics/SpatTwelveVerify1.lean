import TetraStereo.Combinatorics.SpatTwelveCheck

namespace Zakharov.Family.SpatialLift.Twelve
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

theorem pass1 : fast (0,0,0,0,0,1,1) := by decide +kernel

theorem pass3 : fast (0,0,0,0,1,0,1) := by decide +kernel

theorem pass6 : fast (0,0,0,1,0,0,1) := by decide +kernel

theorem pass7 : fast (0,0,0,1,0,1,0) := by decide +kernel

theorem pass8 : fast (0,0,0,1,1,0,0) := by decide +kernel

end Zakharov.Family.SpatialLift.Twelve
