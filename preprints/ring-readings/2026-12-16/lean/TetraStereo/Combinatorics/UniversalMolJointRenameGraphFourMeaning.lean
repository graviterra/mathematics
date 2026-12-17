import TetraStereo.Combinatorics.UniversalMolJointRenameGraphFour
import TetraStereo.Combinatorics.UniversalMolJointSquareFold

/-!
# The source pose set stays fixed when the isotope marks move

The measured quantities and the source constraints refer to the same
four sites in parser order. Membership in a symmetry class is compared
using the metered graph generated from that same parse.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Marks
open OneCenter Rename Fold HexagonCage
open MolQuery (Cert expanded)

def valid (t : Pattern) (p : Map4) :=
  ∃ c, parseAndNormalizeOpenSMILESCertified (input t) = .ok c ∧
    ∃ h : (expanded c).atomCount = 4,
      MolDirection.SourcePose c plan.policy true (p ∘ Fin.cast h)

def same (t : Pattern) (p q : Map4) :=
  ∃ c, parseAndNormalizeOpenSMILESCertified (input t) = .ok c ∧
    ∃ h : (expanded c).atomCount = 4, Related (generated c h) p q

private theorem cast_rows {n : ℕ} {cs : List (Constraint (Fin n))}
    (h : n = 4) (ok : Stage.ready cs = .ready rows) (p : Map4) :
    Realizes cs (p ∘ Fin.cast h) ↔ Realizes rows p := by
  subst n
  cases ok
  rfl

theorem valid_eq (t : Pattern) : valid t = Realizes rows := by
  obtain ⟨c,parse,h,_⟩ := exact_moves t
  have data := compiled t
  rw [prepareM_ok plan true parse,Source.graphM_out] at data
  split at data
  · cases e : rows? plan true (expanded c) with
    | none => rw [e] at data; contradiction
    | some cs =>
      rw [e] at data
      have source (p : Map4) := (rows?_pose plan true e (p ∘ Fin.cast h)).symm.trans
        (cast_rows h data p)
      funext p
      apply propext
      constructor
      · rintro ⟨d,read,k,ok⟩
        cases Except.ok.inj (parse.symm.trans read)
        exact (source p).mp ok
      exact fun hp => ⟨c,parse,h,(source p).mpr hp⟩
  contradiction

theorem same_eq (t : Pattern) : same t = Related (expected t) := by
  obtain ⟨c,parse,h,moves⟩ := exact_moves t
  funext p q
  apply propext
  constructor
  · rintro ⟨d,read,k,g,hg,pr⟩
    cases Except.ok.inj (parse.symm.trans read)
    exact ⟨g,(moves g).mp hg,pr⟩
  rintro ⟨g,hg,pr⟩
  exact ⟨c,parse,h,g,(moves g).mpr hg,pr⟩

theorem plain : same .plain = Related ringGroup := same_eq _
theorem single : same .single = Related mirror := same_eq _
theorem opposite : same .opposite = Related mirror := same_eq _

theorem adjacent : same .adjacent = Proper := by
  rw [same_eq]
  exact funext fun _ => funext fun _ => propext related_trivial

theorem distinct : same .distinct = Proper := by
  rw [same_eq]
  exact funext fun _ => funext fun _ => propext related_trivial

assert_kernel_only valid_eq
assert_kernel_only same_eq
assert_kernel_only plain
assert_kernel_only single
assert_kernel_only opposite
assert_kernel_only adjacent
assert_kernel_only distinct

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Marks
