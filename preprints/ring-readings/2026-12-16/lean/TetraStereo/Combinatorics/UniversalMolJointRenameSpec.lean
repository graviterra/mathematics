import TetraStereo.Combinatorics.UniversalMolJointRenameSource

/-!
# Exact meaning of a symmetry-reduced answer from OpenSMILES

The policy acts on the expanded graph. Two witnesses in the definition
of a class both obey the original geometry and stereo measurements.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open OneCenter HexagonCage.Runtime Lens.Intake.Admit
open MolQuery (Cert expanded PointMap Rows)
open MolMirror.Port.Flux (expandM expandM_out expandM_steps expandCost)
open Source (Answer report rows? Admitted)

variable (d : Plan) (strict : Bool) {src : String} {c : Cert}

theorem runM_error (src : String) (e : ParserError) :
    (runM d strict src).out = .inputError e ↔ parseAndNormalizeOpenSMILESCertified src = .error e := by
  rw [runM_out]
  cases parseAndNormalizeOpenSMILESCertified src with
  | error k => simp
  | ok c =>
    simp only [molM_out]
    cases (d.attach (expanded c).atomCount).isSome <;>
      cases rows? d strict (expanded c) <;> simp [finishM_out, show (finishM (expanded c) none).out = .unsupported from rfl,report]
    split <;> simp

variable (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
include parse

theorem runM_mismatch :
    (runM d strict src).out = .wrongSize ↔ ¬ d.Compatible (expanded c).atomCount := by
  rw [runM_out,parse]
  simp only [molM_out,← d.compatible_iff]
  cases (d.attach (expanded c).atomCount).isSome <;>
    cases rows? d strict (expanded c) <;> simp [finishM_out, show (finishM (expanded c) none).out = .unsupported from rfl,report]
  split <;> simp

theorem runM_unsupported :
    (runM d strict src).out = .unsupported ↔
      d.Compatible (expanded c).atomCount ∧ ¬ MolDirection.Supported (expanded c) := by
  rw [runM_out,parse]
  simp only [molM_out,← d.compatible_iff,← Source.rows?_supported d strict c]
  cases (d.attach (expanded c).atomCount).isSome <;>
    cases rows? d strict (expanded c) <;> simp [finishM_out, show (finishM (expanded c) none).out = .unsupported from rfl,report]
  split <;> simp

theorem runM_classifies (o : Option ℕ) (P : (PointMap (expanded c) → Prop) → Prop)
    (hp : ∀ cs : Rows (expanded c), census (constitution (expanded c)) cs = o ↔
      P (Realizes cs)) :
    (runM d strict src).out = report o ↔
      Admitted d c ∧ P (MolDirection.SourcePose c d.policy strict) := by
  rw [runM_out,parse]
  simp only [molM_out,Admitted,← d.compatible_iff,← Source.rows?_supported d strict c]
  cases (d.attach (expanded c).atomCount).isSome with
  | false => cases o <;> simp [report]
  | true =>
    cases h : rows? d strict (expanded c) with
    | none => cases o <;> simp [finishM,report,unitOp]
    | some cs =>
      have pose : Realizes cs = MolDirection.SourcePose c d.policy strict :=
        funext fun p => propext (Source.rows?_pose d strict h p)
      simpa only [finishM_out,Source.report_inj.eq_iff,ite_true,Option.isSome_some,true_and,
        pose] using hp cs

theorem runM_finite (k : ℕ) :
    (runM d strict src).out = .finite k ↔ Admitted d c ∧
      Representatives (constitution (expanded c)) k (MolDirection.SourcePose c d.policy strict) :=
  runM_classifies d strict parse (some k) (Representatives _ k) (fun cs => census_exact _ cs k)

theorem runM_infinite :
    (runM d strict src).out = .infinite ↔ Admitted d c ∧
      ¬ Covered (constitution (expanded c)) (MolDirection.SourcePose c d.policy strict) :=
  runM_classifies d strict parse none (fun P => ¬ Covered _ P) (fun cs => census_none _ cs)

theorem runM_zero :
    (runM d strict src).out = .finite 0 ↔ Admitted d c ∧
      ¬ ∃ p, MolDirection.SourcePose c d.policy strict p := by
  rw [runM_finite d strict parse]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,_,_,cover⟩ ⟨p,hp⟩
    obtain ⟨i,_⟩ := cover p hp
    exact Fin.elim0 i
  intro no
  exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun p hp => (no ⟨p,hp⟩).elim⟩

assert_kernel_only runM_error
assert_kernel_only runM_mismatch
assert_kernel_only runM_unsupported
assert_kernel_only runM_classifies
assert_kernel_only runM_finite
assert_kernel_only runM_infinite
assert_kernel_only runM_zero
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
