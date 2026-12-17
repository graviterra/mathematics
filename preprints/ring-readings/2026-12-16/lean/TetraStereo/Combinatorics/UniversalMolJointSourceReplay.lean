import TetraStereo.Combinatorics.UniversalMolJointSourceCount
import TetraStereo.Combinatorics.UniversalMolJointSourceReplayPlans

/-!
# Labelled pose counts from ring strings

The probe evaluates only the rational shortcut, never real elimination.
Each successful probe certifies the total counter by `probeM_sound`.
Every geometry is in idealized unit-bond coordinates. All atom labels,
including the generated hydrogen labels, are retained.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay
open Lens.Intake.Admit (Plan)

def score (d : Plan) (src : String) :=
  let r := probeM d true src
  (r.out,r.steps)

#guard score unitBonds "P12P3P1P23" == (some (.finite 2),47449)
#guard score unitBonds "S1SS1" == (some (.finite 1),7946)
#guard score (sulfur (11/3)) "S1SSSSS1" == (some (.finite 6),334177)
#guard score (sulfur (19/9)) "S1SSSSS1" == (some (.finite 0),10215)
#guard score (triangle []) "C1CC1" == (some (.finite 8),9142252)

set_option maxHeartbeats 1000000 in
theorem cage_count : (runM unitBonds true "P12P3P1P23").out = .finite 2 := by
  apply probeM_sound
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem three_count : (runM unitBonds true "S1SS1").out = .finite 1 := by
  apply probeM_sound
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem short_count : (runM (sulfur (19/9)) true "S1SSSSS1").out = .finite 0 := by
  apply probeM_sound
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem six_count : (runM (sulfur (11/3)) true "S1SSSSS1").out = .finite 6 := by
  apply probeM_sound
  decide +kernel

assert_kernel_only cage_count
assert_kernel_only three_count
assert_kernel_only short_count
assert_kernel_only six_count

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Replay
