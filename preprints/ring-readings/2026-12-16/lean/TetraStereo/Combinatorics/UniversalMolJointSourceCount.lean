import TetraStereo.Combinatorics.UniversalMolJointSourceRows
import TetraStereo.Combinatorics.UniversalMolJointChordCounter

/-!
# A total counter for labelled poses from text and finite geometry data

The shortcut may decline. The total counter then applies real elimination
to the same rows. A zero result means no pose satisfies the input.
An infinite result means no finite family covers the proper-motion classes.
The arithmetic RAM bound includes parsing, expansion and compilation.
The real solver retains its instance-dependent recurrence.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source
open OneCenter HexagonCage.Runtime Lens.Intake.Admit
open MolQuery (Cert expanded PointMap)

inductive Answer
  | inputError (e : ParserError)
  | wrongSize
  | unsupported
  | finite (k : ℕ)
  | infinite
  deriving Repr, DecidableEq

def report : Option ℕ → Answer
  | none => .infinite
  | some k => .finite k

def finishM : Stage → Meter Answer
  | .inputError e => unitOp (.inputError e)
  | .wrongSize => unitOp .wrongSize
  | .unsupported => unitOp .unsupported
  | .ready cs => (Chord.acceleratedM cs).localOp report

def finishCost : Stage → ℕ
  | .ready cs => Chord.acceleratedCost cs + 1
  | _ => 1

def quickM : Stage → Meter (Option Answer)
  | .inputError e => unitOp (some (.inputError e))
  | .wrongSize => unitOp (some .wrongSize)
  | .unsupported => unitOp (some .unsupported)
  | .ready cs => (Chord.attemptM cs).localOp (Option.map Answer.finite)

variable (d : Plan) (strict : Bool) (src : String)

def runM : Meter Answer := (prepareM d strict src).next finishM

def probeM : Meter (Option Answer) := (prepareM d strict src).next quickM

def cost :=
  prepareCost d strict src + finishCost (prepareM d strict src).out + 1

theorem finishM_steps (s : Stage) : (finishM s).steps ≤ finishCost s := by
  cases s with
  | ready cs => exact Nat.add_le_add_right (Chord.accelerated_spec cs).2 1
  | _ => exact le_rfl

theorem runM_steps : (runM d strict src).steps ≤ cost d strict src :=
  Nat.add_le_add_right (Nat.add_le_add (prepareM_steps d strict src) (finishM_steps _)) _

theorem probeM_sound {a : Answer} (ok : (probeM d strict src).out = some a) :
    (runM d strict src).out = a := by
  simp only [probeM,runM,Meter.next] at ok ⊢
  cases h : (prepareM d strict src).out with
  | ready cs =>
    simp only [h,quickM,Meter.localOp] at ok
    obtain ⟨k,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [finishM,Meter.localOp,(Chord.accelerated_spec cs).1,Chord.attempt_spec cs k h,report]
  | _ => rw [h] at ok; exact Option.some.inj ok

assert_kernel_only finishM_steps
assert_kernel_only runM_steps
assert_kernel_only probeM_sound

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source
