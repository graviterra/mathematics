import TetraStereo.Combinatorics.LeapScheduleData

/-! # Fixed schedules for distances 1 through 10

Each list is the literal site sequence for its row in schedules.csv.
The kernel checks distinctness, site bounds, length and all six pairs of periods.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Schedule

def sites1 : List ℕ := [
    0,7,14,21,28,35,42]

set_option maxHeartbeats 8000000 in
theorem row1 : Possible 1 (cost 1) := by
  apply possible (xs := sites1)
  decide +kernel

def sites2 : List ℕ := [
    27,34,48,55,111,118,146,167,195,209]

set_option maxHeartbeats 8000000 in
theorem row2 : Possible 2 (cost 2) := by
  apply possible (xs := sites2)
  decide +kernel

def sites3 : List ℕ := [
    0,7,14,21,28,35,42,49,56,63,70,77,84,91,98]

set_option maxHeartbeats 8000000 in
theorem row3 : Possible 3 (cost 3) := by
  apply possible (xs := sites3)
  decide +kernel

def sites4 : List ℕ := [
    14,17,23,33,40,41,62,68,84,90,97,134,149,172,179,183,199,201]

set_option maxHeartbeats 8000000 in
theorem row4 : Possible 4 (cost 4) := by
  apply possible (xs := sites4)
  decide +kernel

def sites5 : List ℕ := [
    9,17,18,20,26,37,40,48,62,63,67,89,94,111,146,169,173,183,189,195,202]

set_option maxHeartbeats 8000000 in
theorem row5 : Possible 5 (cost 5) := by
  apply possible (xs := sites5)
  decide +kernel

def sites6 : List ℕ := [
    4,5,18,20,23,26,27,41,49,52,63,66,68,111,130,134,160,164,172,183,184,199,202,208]

set_option maxHeartbeats 8000000 in
theorem row6 : Possible 6 (cost 6) := by
  apply possible (xs := sites6)
  decide +kernel

def sites7 : List ℕ := [
    7,14,18,20,24,29,40,45,51,65,79,82,96,97,98,113,116,119,130,134,136,153,162,164,
    173,181,184,207]

set_option maxHeartbeats 8000000 in
theorem row7 : Possible 7 (cost 7) := by
  apply possible (xs := sites7)
  decide +kernel

def sites8 : List ℕ := [
    1,2,10,20,22,41,42,49,54,56,58,62,74,75,79,87,90,94,97,99,100,111,116,143,165,173,
    183,193,201,203]

set_option maxHeartbeats 8000000 in
theorem row8 : Possible 8 (cost 8) := by
  apply possible (xs := sites8)
  decide +kernel

def sites9 : List ℕ := [
    6,12,24,25,42,50,51,55,67,78,96,98,100,106,116,124,128,132,139,145,149,150,158,161,
    169,171,177,178,179,188,189,192,197,208]

set_option maxHeartbeats 8000000 in
theorem row9 : Possible 9 (cost 9) := by
  apply possible (xs := sites9)
  decide +kernel

def sites10 : List ℕ := [
    4,10,11,15,16,29,42,44,48,52,59,60,88,91,93,96,103,104,110,111,113,119,124,125,135,
    137,142,143,168,171,175,176,187,197,202]

set_option maxHeartbeats 8000000 in
theorem row10 : Possible 10 (cost 10) := by
  apply possible (xs := sites10)
  decide +kernel

assert_kernel_only row1
assert_kernel_only row2
assert_kernel_only row3
assert_kernel_only row4
assert_kernel_only row5
assert_kernel_only row6
assert_kernel_only row7
assert_kernel_only row8
assert_kernel_only row9
assert_kernel_only row10
end TetraStereo.Combinatorics.Universal.Recover.Schedule
