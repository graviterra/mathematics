import TetraStereo.Combinatorics.UniversalMolAdmitRows
import TetraStereo.Combinatorics.UniversalMolFinishProvenance

/-!
# Certification without a callback

A lookup in the fixed isotope table counts as a local operation.
Integers occupy one word regardless of the number of isotope digits.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
open OneCenter HexagonCage.Runtime

def checksM (m : RawMolecule) :=
  ((Finish.introM m).and (Finish.admissibleM m)).and
    ((localM m).and (forAll m.atoms fun a => unitOp
      (RawMolecule.rule2MassPico? a.element a.isotope?).isSome))

def Accepted (m : RawMolecule) :=
  m.introductionPredecessorsValid? = true ∧ m.Admissible ∧ m.WrittenNeighborExact ∧
    m.ValenceOK ∧ m.Rule2MassesKnown

theorem checksM_iff (m : RawMolecule) : (checksM m).out = true ↔ Accepted m := by
  have hm : (forAll m.atoms fun a => unitOp
      (RawMolecule.rule2MassPico? a.element a.isotope?).isSome).out = m.rule2MassesKnown? := rfl
  simp only [checksM,Meter.and,Meter.both,Finish.introM_out,Finish.admissibleM_out,
    Bool.and_eq_true,RawMolecule.admissible?_eq_true_iff,localM_iff,hm,
    RawMolecule.rule2MassesKnown?_eq_true_iff,Accepted]
  tauto

def checksCost (n : ℕ) :=
  (Finish.introCost n + Finish.admissionCost n + 1) +
    (valenceCost n + rowsCost n + 1 + loop n 1 + 1) + 1

theorem checksM_steps (m : RawMolecule) (n : ℕ) (ha : m.atoms.length ≤ n)
    (hb : m.bonds.length ≤ n) (hp : m.introductionPredecessors.length ≤ n) :
    (checksM m).steps ≤ checksCost n := by
  simp only [checksM,checksCost,Meter.and,Meter.both,forAll,unitOp,cells_const]
  have hi := Finish.introM_steps m n ha hb hp
  have hb' := Finish.admissibleM_steps m n ha hb
  have hl := localM_steps m n ha hb
  have he := loop_mono ha (le_refl 1)
  omega

variable (r : ChemistryNormalizationResult)

def pack (h : Accepted r.parsed) : CertifiedChemistryNormalizationResult :=
  ⟨r,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

def sealM : Meter (Option CertifiedChemistryNormalizationResult) :=
  let c := checksM r.parsed
  ⟨if h : c.out = true then some (pack r ((checksM_iff r.parsed).mp h)) else none,
    c.steps+1⟩

theorem sealM_out : (sealM r).out = r.certify? := by
  simp only [sealM,ChemistryNormalizationResult.certify?]
  have equiv := checksM_iff r.parsed
  simp only [Accepted,← RawMolecule.admissible?_eq_true_iff,
    ← RawMolecule.writtenNeighborExact?_eq_true_iff,← RawMolecule.valenceOK?_eq_true_iff,
    ← RawMolecule.rule2MassesKnown?_eq_true_iff] at equiv
  split_ifs <;> first | rfl | tauto

def sealCost (n : ℕ) := checksCost n + 1

theorem sealM_steps (n : ℕ) (ha : r.parsed.atoms.length ≤ n)
    (hb : r.parsed.bonds.length ≤ n) (hp : r.parsed.introductionPredecessors.length ≤ n) :
    (sealM r).steps ≤ sealCost n :=
  Nat.succ_le_succ (checksM_steps _ n ha hb hp)

assert_kernel_only checksM_iff
assert_kernel_only checksM_steps
assert_kernel_only sealM_out
assert_kernel_only sealM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
