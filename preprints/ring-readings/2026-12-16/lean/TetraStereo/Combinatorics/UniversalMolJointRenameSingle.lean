import TetraStereo.Combinatorics.UniversalMolJointRenameSpec

/-!
# Small certificates for the answer of the full graph counter

If a subgroup already identifies every valid placement, the larger
group does too. Check each supplied generator table against the actual
colors and bonds. There is no need to enumerate the full graph group
to certify the answer in this case.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open OneCenter HexagonCage.Runtime Lens.Intake.Admit
open MolQuery (Cert expanded PointMap Rows)
open MolMirror.Port.Flux (expandM expandM_out expandM_steps expandCost)
open Source (Answer report rows? Admitted)

variable {n : ℕ} (G : Scheme n) (src : String)

def test (m : RawMolecule) (S : Scheme m.atomCount) :=
  S.moves.all fun g => decide ((∀ i, site m (g i) = site m i) ∧
    ∀ i j, bond m (g i) (g j) = bond m i j)

def includes : Bool :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error _ => false
  | .ok c =>
    if h : n = (expanded c).atomCount then test (expanded c) (h ▸ G)
    else false

theorem test_sub {m : RawMolecule} {S : Scheme m.atomCount}
    (ht : test m S = true) : S.moves ⊆ (constitution m).moves := by
  intro g hg
  exact (mem_constitution m g).mpr ⟨S.bijective hg,of_decide_eq_true
    (List.all_eq_true.mp ht g hg)⟩

def Single (cs : List (Constraint (Fin n))) : Prop :=
  (∃ p, Realizes cs p) ∧ ∀ p q, Realizes cs p → Realizes cs q → Related G p q

theorem single_of_cast {m : RawMolecule} (h : n = m.atomCount)
    {cs : List (Constraint (Fin n))} {rs : Rows m} (table : test m (h ▸ G) = true)
    (ready : Source.Stage.ready rs = .ready cs) (one : Single G cs) :
    census (constitution m) rs = some 1 := by
  subst n
  cases ready
  refine (census_one _ _).mpr ⟨one.1,fun p q hp hq => ?_⟩
  obtain ⟨g,hg,e⟩ := one.2 p q hp hq
  exact ⟨g,test_sub table hg,e⟩

theorem runM_one {d : Plan} {strict : Bool} {cs : List (Constraint (Fin n))}
    (ready : (Source.prepareM d strict src).out = .ready cs)
    (table : includes G src = true) (one : Single G cs) :
    (runM d strict src).out = .finite 1 := by
  rw [runM_out]
  unfold includes at table
  cases parse : parseAndNormalizeOpenSMILESCertified src with
  | error e => rw [parse] at table; contradiction
  | ok c =>
    rw [parse] at table
    dsimp only at table
    rw [Source.prepareM_ok d strict parse,Source.graphM_out] at ready
    simp only [molM_out]
    split at table
    · rename_i h
      split at ready
      · rename_i good
        rw [if_pos good]
        cases e : rows? d strict (expanded c) with
        | none => rw [e] at ready; contradiction
        | some rs =>
          rw [e] at ready
          rw [finishM_out,single_of_cast G h table ready one]
          rfl
      contradiction
    contradiction

theorem same_infinite (d : Plan) (strict : Bool) :
    (runM d strict src).out = .infinite ↔ (Source.runM d strict src).out = .infinite := by
  cases parse : parseAndNormalizeOpenSMILESCertified src with
  | error e =>
    rw [(runM_error d strict src e).mpr parse,(Source.runM_error d strict src e).mpr parse]
  | ok c =>
    rw [runM_infinite d strict parse,Source.runM_infinite d strict parse]
    apply and_congr_right
    intro h
    obtain ⟨cs,_,eq⟩ := Source.prepareM_admitted d strict parse h
    rw [← show Realizes cs = MolDirection.SourcePose c d.policy strict from
      funext fun p => propext (eq p),covered_iff]
    rfl

assert_kernel_only test_sub
assert_kernel_only single_of_cast
assert_kernel_only runM_one
assert_kernel_only same_infinite
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
