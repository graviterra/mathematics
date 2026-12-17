import TetraStereo.Combinatorics.UniversalMolAdmitCompact
import TetraStereo.Combinatorics.UniversalMolAdmitPlan
import TetraStereo.Combinatorics.UniversalMolDirectionMeter
import TetraStereo.Combinatorics.UniversalMolWorkExpand

/-!
# From an OpenSMILES string to one typed system of spatial constraints

Failures carry no row list. On success the rows use the expanded atom
order, including hydrogen sites. All rows refer to one common pose.
The cost counts arithmetic RAM operations with preloaded interval arrays.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source
open OneCenter HexagonCage.Runtime Lens.Intake.Admit
open MolQuery (Cert expanded PointMap)
open MolMirror.Port.Flux (expandM expandM_out expandM_steps expandCost)

inductive Stage
  | inputError (e : ParserError)
  | wrongSize
  | unsupported
  | ready {n : ℕ} (cs : List (Constraint (Fin n)))

variable (d : Plan) (strict : Bool)

def pack {n : ℕ} : Option (List (Constraint (Fin n))) → Stage
  | none => .unsupported
  | some cs => .ready cs

def graphM (g : RawMolecule) : Meter Stage :=
  (Meter.mk (d.attach g.atomCount) (g.atoms.length+2)).next fun
    | none => unitOp .wrongSize
    | some extra => (MolDirection.buildM g d.law 1 extra strict).localOp pack

def graphCost (g : RawMolecule) :=
  g.atoms.length + 2 + (match d.attach g.atomCount with
    | none => 1
    | some _ => MolDirection.buildCost g.atomCount g.bonds.length
        (MolGuard.edges g).length 1 strict + 1) + 1

theorem graphM_steps (g : RawMolecule) :
    (graphM d strict g).steps ≤ graphCost d strict g := by
  simp only [graphM,graphCost,Meter.next]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  cases d.attach g.atomCount with
  | none => exact le_rfl
  | some cs => exact Nat.add_le_add_right (MolDirection.build_steps
      g d.law 1 cs strict) 1

def rows? (g : RawMolecule) :=
  MolDirection.build? g (d.policy.law g) (d.policy.extra g) strict

theorem graphM_out (g : RawMolecule) :
    (graphM d strict g).out =
      if (d.attach g.atomCount).isSome then pack (rows? d strict g) else .wrongSize := by
  simp only [graphM,Meter.next,rows?,Plan.policy]
  cases d.attach g.atomCount <;>
    simp [unitOp,Meter.localOp,MolDirection.build_out]

def prepareM (src : String) : Meter Stage :=
  (compactM src).next fun
  | .error e => unitOp (.inputError e)
  | .ok m => (MolMirror.Port.Flux.Hydrogen.rawM m).next (graphM d strict)

def prepareCost (src : String) :=
  compactCost src.toList.length + (match parseAndNormalizeOpenSMILESCertified src with
    | .error _ => 1
    | .ok c => expandCost c.result.parsed.atomCount c.result.parsed.bonds.length +
        graphCost d strict (expanded c) + 1) + 1

theorem prepareM_steps (src : String) :
    (prepareM d strict src).steps ≤ prepareCost d strict src := by
  simp only [prepareM,prepareCost,Meter.next,compactM_out]
  refine Nat.add_le_add_right (Nat.add_le_add (compactM_steps src) ?_) _
  cases parseAndNormalizeOpenSMILESCertified src with
  | error e => exact le_rfl
  | ok c =>
    change (expandM c).steps + (graphM d strict (expandM c).out).steps + 1 ≤ _
    rw [expandM_out]
    exact Nat.add_le_add_right (Nat.add_le_add (expandM_steps c) (graphM_steps d strict _)) _

variable {src : String} {c : Cert}

theorem prepareM_error {e : ParserError} (bad : parseAndNormalizeOpenSMILESCertified src = .error e) :
    (prepareM d strict src).out = .inputError e := by
  simp only [prepareM,Meter.next,compactM_out,bad,keep,unitOp]

theorem prepareM_ok (parse : parseAndNormalizeOpenSMILESCertified src = .ok c) :
    (prepareM d strict src).out = (graphM d strict (expanded c)).out := by
  simp only [prepareM,Meter.next,compactM_out,parse,keep]
  change (graphM d strict (expandM c).out).out = _
  rw [expandM_out]

theorem rows?_supported (c : Cert) :
    (rows? d strict (expanded c)).isSome = true ↔ MolDirection.Supported (expanded c) :=
  MolDirection.build_iff _ _ _ _ c.result.parsed.withExplicitHydrogens_writtenNeighborExact

theorem rows?_pose {cs : MolQuery.Rows (expanded c)}
    (h : rows? d strict (expanded c) = some cs) (p : PointMap (expanded c)) :
    Realizes cs p ↔ MolDirection.SourcePose c d.policy strict p :=
  (MolDirection.realizes_iff _ _ _ _ h p).trans (MolDirection.source_iff strict c d.policy p).symm

assert_kernel_only graphM_steps
assert_kernel_only graphM_out
assert_kernel_only prepareM_steps
assert_kernel_only prepareM_error
assert_kernel_only prepareM_ok
assert_kernel_only rows?_supported
assert_kernel_only rows?_pose
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source
