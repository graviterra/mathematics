import TetraStereo.Combinatorics.LeapScheduleData

/-! # Fixed schedules for distances 11 through 20

Each list is the literal site sequence for its row in schedules.csv.
The kernel checks distinctness, site bounds, length and all six pairs of periods.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Schedule

def sites11 : List ℕ := [
    2,20,25,27,28,32,41,44,52,53,56,57,61,65,66,85,89,93,105,109,111,112,116,117,119,
    132,139,143,145,153,156,160,173,174,176,183,185,188,199,204]

set_option maxHeartbeats 8000000 in
theorem row11 : Possible 11 (cost 11) := by
  apply possible (xs := sites11)
  decide +kernel

def sites12 : List ℕ := [
    2,4,5,7,9,13,17,19,20,21,29,33,38,41,49,53,60,79,85,86,92,99,102,105,124,129,131,
    133,136,141,144,148,150,152,153,154,167,170,181,186,195,198,199,202]

set_option maxHeartbeats 8000000 in
theorem row12 : Possible 12 (cost 12) := by
  apply possible (xs := sites12)
  decide +kernel

def sites13 : List ℕ := [
    4,9,12,20,26,32,35,38,47,49,50,52,59,64,65,71,78,84,86,91,92,103,109,110,111,115,
    131,132,133,138,142,145,146,149,151,153,158,164,165,171,174,182,188,195,198,202,
    204]

set_option maxHeartbeats 8000000 in
theorem row13 : Possible 13 (cost 13) := by
  apply possible (xs := sites13)
  decide +kernel

def sites14 : List ℕ := [
    3,6,10,13,15,17,18,20,21,24,27,29,31,42,44,49,54,55,57,61,62,70,72,75,78,83,84,90,
    100,109,111,116,117,118,121,125,130,132,133,144,146,149,164,169,176,181,188,194,
    198,202,207,208]

set_option maxHeartbeats 8000000 in
theorem row14 : Possible 14 (cost 14) := by
  apply possible (xs := sites14)
  decide +kernel

def sites15 : List ℕ := [
    13,15,18,25,29,33,44,49,55,57,59,64,66,71,74,75,76,81,84,91,93,94,95,96,100,105,
    107,110,111,114,115,117,118,134,147,148,149,151,160,167,172,173,178,187,189,191,
    192,193,194,199,201,202,203,207,209]

set_option maxHeartbeats 8000000 in
theorem row15 : Possible 15 (cost 15) := by
  apply possible (xs := sites15)
  decide +kernel

def sites16 : List ℕ := [
    3,6,12,15,17,20,29,33,35,39,43,44,45,48,53,55,59,61,62,64,77,83,90,92,93,94,98,102,
    103,106,109,110,114,116,117,119,129,130,131,132,135,138,145,146,154,156,160,167,
    169,171,177,179,181,184,187,188,189,196,201]

set_option maxHeartbeats 8000000 in
theorem row16 : Possible 16 (cost 16) := by
  apply possible (xs := sites16)
  decide +kernel

def sites17 : List ℕ := [
    6,7,8,9,10,11,25,29,30,40,41,43,44,48,49,53,57,59,63,64,67,69,79,81,85,86,88,90,
    92,95,96,97,98,99,102,103,117,118,119,121,122,126,128,129,131,136,144,145,152,154,
    159,160,163,164,167,171,182,185,190,192,196,205,208]

set_option maxHeartbeats 8000000 in
theorem row17 : Possible 17 (cost 17) := by
  apply possible (xs := sites17)
  decide +kernel

def sites18 : List ℕ := [
    8,10,11,14,17,18,19,24,27,30,31,37,38,40,44,47,51,54,57,59,63,64,67,71,72,75,76,
    77,91,95,96,97,99,100,103,109,111,112,114,115,120,122,125,128,133,139,144,148,153,
    158,160,161,165,175,176,178,181,186,189,195,197,198,201,202,208]

set_option maxHeartbeats 8000000 in
theorem row18 : Possible 18 (cost 18) := by
  apply possible (xs := sites18)
  decide +kernel

def sites19 : List ℕ := [
    4,5,6,14,16,18,19,23,25,26,33,34,38,42,44,46,48,53,56,57,62,67,73,76,77,78,85,86,
    87,92,94,97,98,99,100,107,114,115,119,125,129,137,141,152,153,159,163,166,171,173,
    175,176,177,179,180,183,185,186,187,190,192,195,196,200,203,204,205,206,209]

set_option maxHeartbeats 8000000 in
theorem row19 : Possible 19 (cost 19) := by
  apply possible (xs := sites19)
  decide +kernel

def sites20 : List ℕ := [
    1,2,3,11,16,18,19,21,25,27,32,34,37,40,41,42,43,44,45,48,53,58,59,60,65,68,77,81,
    87,93,99,102,109,114,115,119,120,122,126,127,132,133,136,140,146,148,152,154,160,
    162,164,166,173,174,175,176,178,179,180,187,188,190,191,194,195,201,203,204,205,
    206]

set_option maxHeartbeats 8000000 in
theorem row20 : Possible 20 (cost 20) := by
  apply possible (xs := sites20)
  decide +kernel

assert_kernel_only row11
assert_kernel_only row12
assert_kernel_only row13
assert_kernel_only row14
assert_kernel_only row15
assert_kernel_only row16
assert_kernel_only row17
assert_kernel_only row18
assert_kernel_only row19
assert_kernel_only row20
end TetraStereo.Combinatorics.Universal.Recover.Schedule
