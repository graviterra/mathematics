import TetraStereo.Combinatorics.UniversalMolEditWalk
import TetraStereo.Combinatorics.UniversalMolFinishGraph
import TetraStereo.Combinatorics.UniversalMolFinishBundle
import TetraStereo.Combinatorics.UniversalMolAdmitCert

/-!
# From text to a checked normalization record with no supplied prices

The bounds cover every source string, including unsuccessful parses.
Both graph updates, finalization, provenance, normalization and sealing
use concrete arithmetic RAM traversals.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
open OneCenter HexagonCage.Runtime

def tail : TailPrice :=
  Finish.prices (fun m => (Finish.bundleM m).steps) (fun r => (sealM r).steps)

def readM (ts : List Token) : Meter (Except ParserError RawMolecule) :=
  (admitM ts).next fun
  | false => unitOp (.error "malformed OpenSMILES branch, component, or bond token placement")
  | true => (Graph.walkM ts {}).next fun
    | .error e => unitOp (.error e)
    | .ok s => Finish.closeM s

theorem readM_eq (ts : List Token) : readM ts = rawM Graph.prices tail ts := by
  simp only [readM,rawM,Graph.walkM_eq]
  have e (s : ParseState) : Finish.closeM s = complete tail s := Finish.closeM_eq _ _ s
  simp only [e,Meter.next]
  cases (admitM ts).out <;> cases (graphM Graph.prices ts {}).out <;> rfl

theorem graphFees_le (ts : List Token) (n : ℕ) (h : ts.length ≤ n) :
    graphFees Graph.prices tail ts ≤ n*(8*n+42) + Finish.closeCost n := by
  unfold graphFees
  split
  · refine Nat.add_le_add ((Graph.paidEdits_prefix ts).trans (by gcongr)) ?_
    cases w : (graphM Graph.prices ts {}).out with
    | error => exact Nat.zero_le _
    | ok st => exact Finish.complete_steps _ _ w n h
  · exact Nat.zero_le _

def inputM (src : String) := (tokensM src).next readM

theorem inputM_out (src : String) : (inputM src).out = parseOpenSMILES src := by
  simp only [inputM,Meter.next,readM_eq,rawM_out]

def inputCost (m : ℕ) := 25*m^2 + 162*m + 248

theorem inputM_steps (src : String) :
    (inputM src).steps ≤ inputCost src.toList.length := by
  let m := src.toList.length
  have len : (tokensM src).out.length ≤ m+2 := lex_length (m+1) src.toList
  have lex := lex_steps (m+1) src.toList m le_rfl
  have t : (tokensM src).steps ≤ (m+1)*(8*m+21) + 2*m+5 := by
    simp only [tokensM,Meter.next]
    unfold m at *
    omega
  have gr := graphFees_le (tokensM src).out (m+2) len
  have rd := rawM_steps Graph.prices tail (tokensM src).out
  have eq : inputCost m = (m+1)*(8*m+21) + 2*m+5 +
      (4*(m+2)+5 + ((m+2)*(8*(m+2)+42) + Finish.closeCost (m+2))) + 1 := by
    unfold inputCost Finish.closeCost
    ring
  change (tokensM src).steps + (readM (tokensM src).out).steps + 1 ≤ inputCost m
  rw [eq,readM_eq]
  omega

def finishM (m : RawMolecule) :
    Meter (Except ParserError CertifiedChemistryNormalizationResult) :=
  (Finish.bundleM m).next fun r => (sealM r).localOp fun
    | some c => .ok c
    | none => .error "normalized molecule failed structural, valence, or Rule-2 mass admission"

theorem finishM_eq (m : RawMolecule) : finishM m = certifyM tail m := by
  simp only [finishM,certifyM,Meter.next,Meter.localOp,Finish.bundleM_out,sealM_out]
  rfl

theorem finishM_steps (m : RawMolecule) (n : ℕ) (ha : m.atoms.length ≤ n)
    (hb : m.bonds.length ≤ n) (hp : m.introductionPredecessors.length ≤ n) :
    (finishM m).steps ≤ 22*n^2 + 54*n + 54 := by
  have b : (normalizeRawMolecule m).parsed.bonds.length ≤ n := by
    simpa only [normalizeRawMolecule,RawMolecule.normalizeUnspecifiedBonds,List.length_map] using hb
  have s := sealM_steps (normalizeRawMolecule m) n ha b hp
  have u := Finish.bundleM_steps m n ha hb
  simp only [finishM,Meter.next,Meter.localOp,Finish.bundleM_out]
  refine (Nat.add_le_add_right (Nat.add_le_add u (Nat.add_le_add_right s 1)) 1).trans_eq ?_
  unfold Finish.bundleCost sealCost checksCost Finish.introCost Finish.admissionCost
    Finish.prefixCost Finish.parentCost valenceCost indicesCost rowsCost loop
  ring

def fullM (src : String) : Meter (Except ParserError CertifiedChemistryNormalizationResult) :=
  (inputM src).next fun
    | .error e => unitOp (.error e)
    | .ok mol => finishM mol

theorem fullM_eq (src : String) : fullM src = intakeM Graph.prices tail src := by
  simp only [fullM,inputM,intakeM,Meter.next,finishM_eq,readM_eq]
  cases (rawM Graph.prices tail (tokensM src).out).out <;> dsimp only <;> congr 1
  all_goals omega

theorem fullM_out (src : String) :
    (fullM src).out = parseAndNormalizeOpenSMILESCertified src := by
  rw [fullM_eq,intakeM_out]

def fullCost (m : ℕ) := 47*m^2 + 304*m + 499

theorem fullM_steps (src : String) : (fullM src).steps ≤ fullCost src.toList.length := by
  let m := src.toList.length
  have eq : fullCost m = inputCost m + (22*(m+2)^2 + 54*(m+2) + 54) + 1 := by
    unfold fullCost inputCost
    ring
  simp only [fullM,Meter.next,inputM_out]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add (inputM_steps src) ?_) 1) eq.symm.le
  cases e : parseOpenSMILES src with
  | error => simp only [unitOp]; omega
  | ok mol =>
    obtain ⟨ha,hb,hp,_⟩ := Finish.parsed_bounds e
    exact finishM_steps mol _ ha hb hp

assert_kernel_only readM_eq
assert_kernel_only inputM_out
assert_kernel_only inputM_steps
assert_kernel_only finishM_eq
assert_kernel_only finishM_steps
assert_kernel_only fullM_eq
assert_kernel_only fullM_out
assert_kernel_only fullM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
