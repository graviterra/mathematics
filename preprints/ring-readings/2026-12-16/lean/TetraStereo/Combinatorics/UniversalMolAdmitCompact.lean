import TetraStereo.Combinatorics.UniversalMolAdmitRead
import TetraStereo.Combinatorics.UniversalMolFinishStable

/-!
# Certified parsing for spatial queries without annotation materialization

Only the normalized graph passes to expansion. Preserve the exact error
string on every failing input. Parser provenance, structural checks and
bond normalization are reused only on the parser's own success branch.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
open OneCenter HexagonCage.Runtime

def readyM (m : RawMolecule) :=
  (localM m).and (forAll m.atoms fun a =>
    unitOp (RawMolecule.rule2MassPico? a.element a.isotope?).isSome)

theorem readyM_eq {src : String} {m : RawMolecule} (h : parseOpenSMILES src = .ok m) :
    (readyM m).out = (checksM (normalizeRawMolecule m).parsed).out := by
  obtain ⟨e,i,a⟩ := Finish.parsed_stable h
  change _ = (checksM m.normalizeUnspecifiedBonds).out
  rw [e]
  simp only [checksM,Meter.and,Meter.both,Finish.introM_out,Finish.admissibleM_out,i,
    m.admissible?_eq_true_iff.mpr a,Bool.true_and]
  rfl

def keep : Except ParserError CertifiedChemistryNormalizationResult → Except ParserError RawMolecule
  | .error e => .error e
  | .ok c => .ok c.result.parsed

def certifyGraphM (m : RawMolecule) : Meter (Except ParserError RawMolecule) :=
  (readyM m).localOp fun yes => if yes then .ok m else
    .error "normalized molecule failed structural, valence, or Rule-2 mass admission"

theorem certifyGraphM_out {src : String} {m : RawMolecule} (h : parseOpenSMILES src = .ok m) :
    (certifyGraphM m).out = keep (finishM m).out := by
  simp only [certifyGraphM,Meter.localOp,readyM_eq h,finishM,Meter.next,
    Finish.bundleM_out,sealM]
  split_ifs
  · exact congrArg Except.ok (Finish.parsed_stable h).1.symm
  · rfl

def compactM (src : String) : Meter (Except ParserError RawMolecule) :=
  (inputM src).next fun
  | .error e => unitOp (.error e)
  | .ok m => certifyGraphM m

theorem compactM_out (src : String) :
    (compactM src).out = keep (parseAndNormalizeOpenSMILESCertified src) := by
  rw [← fullM_out]
  simp only [compactM,fullM,Meter.next,inputM_out]
  cases h : parseOpenSMILES src with
  | error e => rfl
  | ok m => exact certifyGraphM_out h

def compactCost (m : ℕ) := 33*m^2 + 211*m + 329

theorem certifyGraphM_steps (m : RawMolecule) (n : ℕ) (ha : m.atoms.length ≤ n)
    (hb : m.bonds.length ≤ n) : (certifyGraphM m).steps ≤ 8*n^2 + 17*n + 14 := by
  simp only [certifyGraphM,readyM,Meter.localOp,Meter.and,Meter.both,forAll,unitOp,cells_const]
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (localM_steps m n ha hb)
    (loop_mono ha le_rfl)) 1) 1).trans_eq ?_
  unfold valenceCost indicesCost rowsCost loop
  ring

theorem compactM_steps (src : String) :
    (compactM src).steps ≤ compactCost src.toList.length := by
  let k := src.toList.length
  have eq : compactCost k = inputCost k + (8*(k+2)^2 + 17*(k+2) + 14) + 1 := by
    unfold compactCost inputCost
    ring
  simp only [compactM,Meter.next,inputM_out]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add (inputM_steps src) ?_) 1) eq.symm.le
  cases e : parseOpenSMILES src with
  | error => simp only [unitOp]; omega
  | ok mol =>
    obtain ⟨ha,hb,_⟩ := Finish.parsed_bounds e
    exact certifyGraphM_steps mol _ ha hb

theorem compact_savings {src : String} {m : RawMolecule} (h : parseOpenSMILES src = .ok m) :
    (compactM src).steps + (Finish.bundleM m).steps + (Finish.introM m).steps +
      (Finish.admissibleM m).steps + 4 = (fullM src).steps := by
  have norm : (normalizeRawMolecule m).parsed = m := (Finish.parsed_stable h).1
  simp only [compactM,fullM,Meter.next,inputM_out,h,certifyGraphM,finishM,
    Finish.bundleM_out,Meter.localOp,sealM,norm,checksM,readyM,Meter.and,Meter.both]
  omega

assert_kernel_only readyM_eq
assert_kernel_only certifyGraphM_out
assert_kernel_only compactM_out
assert_kernel_only compactM_steps
assert_kernel_only compact_savings
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
