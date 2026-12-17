import TetraStereo.Combinatorics.UniversalMolFinishGraph

/-!
# Reusing the checks made by the public parser

Default resolution is idempotent because the replacement kind is either
single or aromatic. This local proof needs only the parser's dependencies.
See also OneCenter/P93SourceNormalizationIdempotence for the wider
normalization pipeline. Certification must still check the remaining
obligations, including valence, written neighbors and Rule 2 mass data.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
open OneCenter

private theorem bond_stable (m g : RawMolecule) (b : RawBond) :
    g.normalizeUnspecifiedBond (m.normalizeUnspecifiedBond b) = m.normalizeUnspecifiedBond b := by
  rcases b with ⟨i,j,k⟩
  cases k with
  | unspecified =>
    cases h : m.atomAt? i <;> cases f : m.atomAt? j <;>
      simp only [RawMolecule.normalizeUnspecifiedBond,h,f,RawMolecule.defaultBondKind]
    split_ifs <;> rfl
  | _ => rfl

private theorem normalized_stable (m : RawMolecule) :
    m.normalizeUnspecifiedBonds.normalizeUnspecifiedBonds = m.normalizeUnspecifiedBonds := by
  simp only [RawMolecule.normalizeUnspecifiedBonds,List.map_map,Function.comp_def,bond_stable]

private theorem finalized_admissible {st : ParseState} {m : RawMolecule}
    (h : finalizeParseState st = .ok m) : m.Admissible := by
  simp only [finalizeParseState] at h
  split_ifs at h
  cases h
  exact (RawMolecule.admissible?_eq_true_iff _).mp (by assumption)

theorem parsed_stable {src : String} {m : RawMolecule} (h : parseOpenSMILES src = .ok m) :
    m.normalizeUnspecifiedBonds = m ∧ m.introductionPredecessorsValid? = true ∧ m.Admissible := by
  obtain ⟨st,_,done⟩ := parsed_split ⟨fun _ _ => 0,fun _ _ => 0⟩ h
  have f := (closeM_ok.mp done).1
  refine ⟨?_,(parseOpenSMILES_introduction_valid src m h).2,finalized_admissible f⟩
  rw [released f]
  exact normalized_stable _

assert_kernel_only parsed_stable
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
