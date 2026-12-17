import TetraStereo.Combinatorics.UniversalMolJointEnvelopeMeter
import TetraStereo.Combinatorics.UniversalMolJointSheets

/-!
# Work to generate all vertical derivative lists

Each candidate pays for its degree, successive derivatives and the
cells copied when concatenating the derivative lists.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Work HexagonCage.Runtime

private def seriesM (e : Plane) :=
  (planeDegreeM e).next fun n => towerM n e

private def seriesCost (e : Plane) := exprNodes e + towerCost e.degree e + 1

private theorem seriesM_out (e : Plane) : (seriesM e).out = tower e.degree e := by
  simp only [seriesM,Meter.next,planeDegreeM_out,towerM_out]

private theorem seriesM_steps (e : Plane) : (seriesM e).steps = seriesCost e := by
  simp only [seriesM,Meter.next,planeDegreeM_out,planeDegreeM_steps,towerM_steps,seriesCost]

def jetsM (f : Graph) : Meter (List Plane) :=
  (candidatesM f).next fun es => concatMap es seriesM

def jetsCost (f : Graph) :=
  candidatesCost f + cells (candidates f) (fun e => seriesCost e + (tower e.degree e).length) + 1

@[simp] theorem jetsM_out (f : Graph) : (jetsM f).out = jets f := by
  simp only [jetsM,Meter.next,candidatesM_out,concatMap,seriesM_out,jets]

theorem jetsM_steps (f : Graph) : (jetsM f).steps = jetsCost f := by
  simp only [jetsM,Meter.next,candidatesM_out,candidatesM_steps,concatMap,
    seriesM_out,seriesM_steps,jetsCost]

assert_kernel_only jetsM_out
assert_kernel_only jetsM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
