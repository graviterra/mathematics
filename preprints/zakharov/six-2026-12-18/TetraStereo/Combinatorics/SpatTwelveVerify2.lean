import TetraStereo.Combinatorics.SpatTwelveCheck

namespace Zakharov.Family.SpatialLift.Twelve
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

theorem pass5 : fast (0,0,0,0,2,0,0) := by decide +kernel

theorem pass9 : fast (0,0,0,2,0,0,0) := by decide +kernel

theorem pass10 : fast (0,0,1,0,0,0,1) := by decide +kernel

theorem pass11 : fast (0,0,1,0,0,1,0) := by decide +kernel

theorem pass12 : fast (0,0,1,0,1,0,0) := by decide +kernel

end Zakharov.Family.SpatialLift.Twelve
