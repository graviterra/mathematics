import TetraStereo.Combinatorics.UniversalMolFinish
import TetraStereo.Combinatorics.UniversalMolEditState

/-!
# Token and source bounds for completed graphs

The state invariant for the shared token walk applies before graph validation.
Finalization preserves the size bounds even for neighbor rows at ring endpoints.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
open OneCenter HexagonCage.Runtime

theorem complete_steps (norm : RawMolecule → ℕ) (cert : ChemistryNormalizationResult → ℕ)
    {cost : Edits} {ts : List Token} {st : ParseState}
    (h : (graphM cost ts {}).out = .ok st) (n : ℕ) (hn : ts.length ≤ n) :
    (complete (prices norm cert) st).steps ≤ closeCost n := by
  rw [← closeM_eq]
  have s := Graph.graphM_sized h
  exact closeM_steps st n (s.atoms.trans hn) (s.bonds.trans hn) (s.introLength.trans hn)

theorem parsed_split {src : String} {m : RawMolecule} (e : Edits)
    (h : parseOpenSMILES src = .ok m) :
    ∃ st, (graphM e (tokensM src).out {}).out = .ok st ∧ (closeM st).out = .ok m := by
  simp only [parseOpenSMILES,parseChars] at h
  simp only [tokensM,Meter.next,graphM_out]
  split at h
  · cases w : parseCharsFuel (src.toList.length + 1) src.toList {} with
    | error err => rw [w] at h; contradiction
    | ok st =>
      refine ⟨st,rfl,closeM_ok.mpr ?_⟩
      cases f : finalizeParseState st with
      | error err => rw [w] at h; simp only [f] at h; contradiction
      | ok g =>
        simp only [w,f] at h
        split at h <;> cases h
        exact ⟨rfl,by assumption⟩
  contradiction

theorem parsed_bounds {src : String} {m : RawMolecule} (h : parseOpenSMILES src = .ok m) :
    let n := src.toList.length + 2
    m.atoms.length ≤ n ∧ m.bonds.length ≤ n ∧ m.introductionPredecessors.length ≤ n ∧
      m.neighborOrder.length ≤ n ∧ ∀ row ∈ m.neighborOrder, row.length ≤ 2*n := by
  obtain ⟨st,walk,done⟩ := parsed_split ⟨fun _ _ => 0,fun _ _ => 0⟩ h
  have s := Graph.graphM_sized walk
  have l : (tokensM src).out.length ≤ src.toList.length + 2 :=
    lex_length (src.toList.length+1) src.toList
  obtain rfl := released (closeM_ok.mp done).1
  refine ⟨s.atoms.trans l,?_,s.introLength.trans l,s.order.trans l,
    s.width.mono (Nat.mul_le_mul_left _ l)⟩
  simpa only [RawMolecule.normalizeUnspecifiedBonds,List.length_map] using s.bonds.trans l

assert_kernel_only complete_steps
assert_kernel_only parsed_split
assert_kernel_only parsed_bounds
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
