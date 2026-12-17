import TetraStereo.Combinatorics.UniversalMolFinishProvenance

/-!
# Quadratic bound for closing a parse and validating its provenance

The two operations run only on the branches reaching them. Replacing the
corresponding callback prices with the meters below preserves both fields
of the existing complete call. Normalization of chemical annotations and
certification follow later and have no influence here.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
open OneCenter HexagonCage.Runtime

def closeM (s : ParseState) : Meter (Except ParserError RawMolecule) :=
  (finalizeM s).next fun
  | .error e => unitOp (.error e)
  | .ok m => (provenanceM m).localOp fun ok =>
    if ok then .ok m else .error "inconsistent parser introduction metadata"

def prices (norm : RawMolecule → ℕ) (cert : ChemistryNormalizationResult → ℕ) : TailPrice :=
  ⟨fun s => (finalizeM s).steps,fun m => (provenanceM m).steps,norm,cert⟩

theorem closeM_eq (norm : RawMolecule → ℕ) (cert : ChemistryNormalizationResult → ℕ)
    (s : ParseState) :
    closeM s = complete (prices norm cert) s := by
  simp only [closeM, complete, prices, Meter.next, Meter.localOp, finalizeM_out, provenanceM_out]
  cases finalizeParseState s <;> rfl

def closeCost (n : ℕ) := 9*n^2 + 17*n + 22

theorem closeCost_eq (n : ℕ) : closeCost n = finalCost n + (introCost n + 1 + 1) + 1 := by
  unfold closeCost finalCost admissionCost introCost prefixCost parentCost loop
  ring

theorem closeM_steps (st : ParseState) (n : ℕ) (ha : st.atoms.length ≤ n)
    (hb : st.bonds.length ≤ n) (hp : st.introductionPredecessors.length ≤ n) :
    (closeM st).steps ≤ closeCost n := by
  have f := finalizeM_steps st n ha hb
  simp only [closeM, Meter.next, finalizeM_out, closeCost_eq]
  cases h : finalizeParseState st with
  | error e => simp only [unitOp]; omega
  | ok m =>
    obtain rfl := released h
    have b : st.molecule.normalizeUnspecifiedBonds.bonds.length ≤ n := by
      simpa only [RawMolecule.normalizeUnspecifiedBonds,List.length_map] using hb
    have w := provenanceM_steps st.molecule.normalizeUnspecifiedBonds n ha b hp
    simp only [Meter.localOp]
    omega

theorem closeM_ok {st : ParseState} {m : RawMolecule} :
    (closeM st).out = .ok m ↔
      finalizeParseState st = .ok m ∧ m.parserIntroductionValid? = true := by
  simp only [closeM, Meter.next, finalizeM_out]
  cases finalizeParseState st with
  | error _ => simp [unitOp]
  | ok g =>
    simp only [Meter.localOp,provenanceM_out,Except.ok.injEq]
    split <;> simp_all <;> rintro rfl <;> assumption

assert_kernel_only closeM_eq
assert_kernel_only closeCost_eq
assert_kernel_only closeM_steps
assert_kernel_only closeM_ok
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
