import TetraStereo.Combinatorics.LiftZColumns

namespace Zakharov.Family.LiftZ.Columns
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000
private theorem s0 : sector 0 = true := by decide +kernel
private theorem s1 : sector 1 = true := by decide +kernel
private theorem s2 : sector 2 = true := by decide +kernel
private theorem s3 : sector 3 = true := by decide +kernel
private theorem s4 : sector 4 = true := by decide +kernel
private theorem s5 : sector 5 = true := by decide +kernel
private theorem s7 : sector 7 = true := by decide +kernel
private theorem s8 : sector 8 = true := by decide +kernel

theorem all_sectors (a : ℕ) (ha : a < 9) : sector a = true := by
  interval_cases a
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact test
  · exact s7
  · exact s8

assert_kernel_only all_sectors
end Zakharov.Family.LiftZ.Columns
