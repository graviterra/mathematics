import TetraStereo.Combinatorics.UniversalMolJointRenameGraphSource
import TetraStereo.Combinatorics.UniversalMolJointSourceFour
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldGroup

/-!
# Changing only isotope positions on the unit four-cycle

Each string passes through certified parsing, hydrogen expansion and
the same unit-bond compiler. The second check compares the generated
automorphisms to an explicit list in both directions, independently of
the order in which search produces them.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Marks
open OneCenter Rename Fold
open MolQuery (Cert expanded)

inductive Pattern where
  | plain
  | single
  | opposite
  | adjacent
  | distinct

def input : Pattern → String
  | .plain => "S1SSS1"
  | .single => "[34S]1SSS1"
  | .opposite => "[34S]1S[33S]S1"
  | .adjacent => "[34S]1[33S]SS1"
  | .distinct => "[32S]1[33S][34S][36S]1"

def expected : Pattern → Scheme 4
  | .plain => ringGroup
  | .single | .opposite => mirror
  | .adjacent | .distinct => Rename.trivial 4

private def matchesRows : Stage → Bool
  | .ready (n := n) cs => if h : n = 4 then decide ((h ▸ cs) = rows) else false
  | _ => false

private theorem matchesRows_ok (s : Stage) (h : matchesRows s = true) : s = .ready rows := by
  cases s with
  | @ready n cs =>
    by_cases e : n = 4
    · subst n
      simp [matchesRows] at h
      rw [h]
    simp [matchesRows,e] at h
  | _ => contradiction

set_option maxHeartbeats 3500000 in
theorem compiled (t : Pattern) : (prepareM plan true (input t)).out = .ready rows := by
  cases t
  · exact compiler
  all_goals apply matchesRows_ok; decide +kernel

def generated (c : Cert) (h : (expanded c).atomCount = 4) : Scheme 4 :=
  h ▸ (constitutionM (expanded c)).out

def subtest (G H : Scheme 4) : Bool :=
  G.moves.all fun g => H.moves.any fun h => (List.finRange 4).all fun i => decide (g i = h i)

theorem subtest_sound {G H : Scheme 4} (h : subtest G H = true) :
    ∀ g ∈ G.moves, g ∈ H.moves := by
  intro g hg
  obtain ⟨f,hf,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h g hg)
  have same : g = f := funext fun i =>
    of_decide_eq_true (List.all_eq_true.mp eq i (List.mem_finRange i))
  rwa [same]

def checkMoves (t : Pattern) : Bool :=
  match parseAndNormalizeOpenSMILESCertified (input t) with
  | .error _ => false
  | .ok c =>
    if h : (expanded c).atomCount = 4 then
      subtest (generated c h) (expected t) && subtest (expected t) (generated c h)
    else false

#guard checkMoves .plain
#guard checkMoves .single
#guard checkMoves .opposite
#guard checkMoves .adjacent
#guard checkMoves .distinct

set_option maxHeartbeats 3500000 in
theorem checked (t : Pattern) : checkMoves t = true := by
  cases t <;> decide +kernel

theorem exact_moves (t : Pattern) :
    ∃ c, parseAndNormalizeOpenSMILESCertified (input t) = .ok c ∧
      ∃ h : (expanded c).atomCount = 4, ∀ g,
        g ∈ (generated c h).moves ↔ g ∈ (expected t).moves := by
  have ok := checked t
  unfold checkMoves at ok
  cases parse : parseAndNormalizeOpenSMILESCertified (input t) with
  | error e => rw [parse] at ok; contradiction
  | ok c =>
    rw [parse] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true] at ok
      obtain ⟨sub,sup⟩ := ok
      exact ⟨c,rfl,h,fun g => ⟨subtest_sound sub g,subtest_sound sup g⟩⟩
    contradiction

assert_kernel_only compiled
assert_kernel_only subtest_sound
assert_kernel_only checked
assert_kernel_only exact_moves

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Marks
