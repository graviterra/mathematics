import TetraStereo.Combinatorics.UniversalMolLensIntakeWalk

/-!
# Certified intake with shared lexer and explicit graph charges
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake

open OneCenter HexagonCage.Runtime


structure TailPrice where
  finalize : ParseState → ℕ
  provenance : RawMolecule → ℕ
  normalize : RawMolecule → ℕ
  certify : ChemistryNormalizationResult → ℕ

variable (e : Edits) (p : TailPrice)

def complete (st : ParseState) : Meter (Except ParserError RawMolecule) :=
  (Meter.mk (finalizeParseState st) (p.finalize st)).next fun
  | .error err => unitOp (.error err)
  | .ok mol => ⟨if mol.parserIntroductionValid? then .ok mol else
       .error "inconsistent parser introduction metadata",p.provenance mol+1⟩

def certifyM (mol : RawMolecule) : Meter (Except ParserError CertifiedChemistryNormalizationResult) :=
  (Meter.mk (normalizeRawMolecule mol) (p.normalize mol)).next fun r =>
    ⟨match r.certify? with
     | some c => .ok c
     | none => .error "normalized molecule failed structural, valence, or Rule-2 mass admission",
     p.certify r+1⟩

def rawM (ts : List Token) : Meter (Except ParserError RawMolecule) :=
  (admitM ts).next fun
  | false => unitOp (.error "malformed OpenSMILES branch, component, or bond token placement")
  | true => (graphM e ts {}).next fun
     | .error err => unitOp (.error err)
     | .ok st => complete p st

def tokensM (src : String) : Meter (List Token) :=
  (Meter.mk src.toList (src.toList.length + 1)).next fun cs =>
    (Meter.mk (cs.length + 1) (cs.length + 1)).next fun n => lexM n cs

theorem rawM_out (src : String) :
    (rawM e p (tokensM src).out).out = parseOpenSMILES src := by
  simp only [rawM,tokensM,Meter.next,admitM,admit_eq,graphM_out,parseOpenSMILES,
    openSMILESSyntaxValid,parseChars,complete]
  cases openSMILESSyntaxValidFuel (src.toList.length+1) src.toList {} with
  | false => rfl
  | true =>
    cases parseCharsFuel (src.toList.length+1) src.toList {} with
    | error => rfl
    | ok st => cases h : finalizeParseState st <;> simp [h,unitOp]

def intakeM (src : String) : Meter (Except ParserError CertifiedChemistryNormalizationResult) :=
  (tokensM src).next fun ts =>
    (rawM e p ts).next fun
    | .error err => unitOp (.error err)
    | .ok mol => certifyM p mol

theorem intakeM_out (src : String) :
    (intakeM e p src).out = parseAndNormalizeOpenSMILESCertified src := by
  simp only [intakeM,Meter.next,rawM_out,parseAndNormalizeOpenSMILESCertified,
    parseAndNormalizeOpenSMILES]
  cases parseOpenSMILES src with
  | error => rfl
  | ok mol => rfl

def overhead (m : ℕ) : ℕ := (m+1)*(8*m+21) + 6*m+22

def graphFees (ts : List Token) : ℕ :=
  if (admitM ts).out then paidEdits e ts {} +
    match (graphM e ts {}).out with
    | .error _ => 0
    | .ok st => (complete p st).steps
  else 0

theorem rawM_steps (ts : List Token) :
    (rawM e p ts).steps ≤ 4*ts.length + 5 + graphFees e p ts := by
  have := graphM_steps e ts {}
  simp only [rawM,Meter.next,admit_steps,graphFees]
  cases (admitM ts).out with
  | false => simp [unitOp]; omega
  | true => cases (graphM e ts {}).out <;> simp [unitOp] <;> omega

def fees (src : String) : ℕ :=
  graphFees e p (tokensM src).out +
    match parseOpenSMILES src with
    | .error _ => 0
    | .ok mol => (certifyM p mol).steps

theorem intakeM_steps (src : String) :
    (intakeM e p src).steps ≤ overhead src.toList.length + fees e p src := by
  have h := rawM_steps e p (tokensM src).out
  have k := lex_steps (src.toList.length+1) src.toList src.toList.length le_rfl
  have l := lex_length (src.toList.length+1) src.toList
  have w : (tokensM src).out.length ≤ src.toList.length+1+1 := l
  have r : (tokensM src).steps ≤ (src.toList.length+1)*(8*src.toList.length+21)
        + 2*src.toList.length+5 := by
    simp only [tokensM,Meter.next]
    omega
  simp only [intakeM, Meter.next, rawM_out, overhead, fees]
  cases parseOpenSMILES src <;> simp only [unitOp] <;> omega


/-- Malformed syntax never reaches the graph. The full certified call
has a price independent of the six residual operations in this case. -/
theorem intakeM_invalid (src : String) (h : openSMILESSyntaxValid src = false) :
    (intakeM e p src).steps ≤ overhead src.toList.length := by
  have test : (admitM (tokensM src).out).out = false :=
    (admit_eq (src.toList.length+1) src.toList {}).trans h
  have z : fees e p src = 0 := by
    simp [fees, graphFees, test, parseOpenSMILES, h]
  simpa only [z, Nat.add_zero] using intakeM_steps e p src

assert_kernel_only intakeM_invalid

assert_kernel_only intakeM_out
assert_kernel_only intakeM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake
