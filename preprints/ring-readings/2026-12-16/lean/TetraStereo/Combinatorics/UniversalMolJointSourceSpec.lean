import TetraStereo.Combinatorics.UniversalMolJointSourceCount

/-!
# What every answer from the text counter means

The classes use the complete expanded atom labels and proper rigid motions.
A parser error takes precedence over a size mismatch. A compatible size
is required before testing stereochemical support. The predicates below
refer directly to placements satisfying the source data.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source
open OneCenter HexagonCage HexagonStrip Lens.Intake.Admit
open MolQuery (Cert expanded PointMap)

variable (d : Plan) (strict : Bool) {src : String} {c : Cert}

theorem runM_error (src : String) (e : ParserError) :
    (runM d strict src).out = .inputError e ↔ parseAndNormalizeOpenSMILESCertified src = .error e := by
  simp only [runM,Runtime.Meter.next]
  cases h : parseAndNormalizeOpenSMILESCertified src with
  | error k => simp [prepareM_error d strict h,finishM,Runtime.unitOp]
  | ok c =>
    rw [prepareM_ok d strict h,graphM_out]
    cases (d.attach (expanded c).atomCount).isSome <;>
      cases rows? d strict (expanded c) <;>
      simp [pack,finishM,Runtime.unitOp,Runtime.Meter.localOp,report]
    split <;> simp

variable (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
include parse

theorem runM_mismatch :
    (runM d strict src).out = .wrongSize ↔ ¬ d.Compatible (expanded c).atomCount := by
  simp only [runM,Runtime.Meter.next,prepareM_ok d strict parse,graphM_out,← d.compatible_iff]
  cases (d.attach (expanded c).atomCount).isSome <;>
    cases rows? d strict (expanded c) <;>
    simp [pack,finishM,Runtime.unitOp,Runtime.Meter.localOp,report]
  split <;> simp

theorem runM_unsupported :
    (runM d strict src).out = .unsupported ↔
      d.Compatible (expanded c).atomCount ∧ ¬ MolDirection.Supported (expanded c) := by
  simp only [runM,Runtime.Meter.next,prepareM_ok d strict parse,graphM_out,
    ← d.compatible_iff,← rows?_supported d strict c]
  cases (d.attach (expanded c).atomCount).isSome <;>
    cases rows? d strict (expanded c) <;>
    simp [pack,finishM,Runtime.unitOp,Runtime.Meter.localOp,report]
  split <;> simp

def Admitted (d : Plan) (c : Cert) :=
  d.Compatible (expanded c).atomCount ∧ MolDirection.Supported (expanded c)

omit parse in
theorem report_inj : Function.Injective report := by
  rintro (_|k) (_|l) <;> simp [report]

theorem runM_classifies (o : Option ℕ) (P : (PointMap (expanded c) → Prop) → Prop)
    (hp : ∀ cs : MolQuery.Rows (expanded c), count cs = o ↔ P (Realizes cs)) :
    (runM d strict src).out = report o ↔
      Admitted d c ∧ P (MolDirection.SourcePose c d.policy strict) := by
  simp only [runM,Runtime.Meter.next,prepareM_ok d strict parse,graphM_out,Admitted,
    ← d.compatible_iff,← rows?_supported d strict c]
  cases (d.attach (expanded c).atomCount).isSome with
  | false => cases o <;> simp [finishM,report,Runtime.unitOp]
  | true =>
    cases h : rows? d strict (expanded c) with
    | none => cases o <;> simp [pack,finishM,report,Runtime.unitOp]
    | some cs =>
      have pose : Realizes cs = MolDirection.SourcePose c d.policy strict :=
        funext fun p => propext (rows?_pose d strict h p)
      simpa only [pack,finishM,Runtime.Meter.localOp,(Chord.accelerated_spec cs).1,
        report_inj.eq_iff,ite_true,Option.isSome_some,true_and,pose] using hp cs

def Representatives {n : ℕ} (k : ℕ) (P : (Fin n → V) → Prop) :=
  ∃ p : Fin k → (Fin n → V), (∀ i, P (p i)) ∧
    (∀ i j, Proper (p i) (p j) → i = j) ∧
    ∀ q, P q → ∃ i, Proper q (p i)

def Covered {n : ℕ} (P : (Fin n → V) → Prop) :=
  ∃ reps : Finset ((Fin n → V)), (∀ q ∈ reps, P q) ∧
    ∀ p, P p → ∃ q ∈ reps, Proper p q

theorem runM_finite (k : ℕ) :
    (runM d strict src).out = .finite k ↔
      Admitted d c ∧ Representatives k (MolDirection.SourcePose c d.policy strict) :=
  runM_classifies d strict parse (some k) (Representatives k) (fun cs => count_exact cs k)

theorem runM_zero :
    (runM d strict src).out = .finite 0 ↔
      Admitted d c ∧ ¬ ∃ p, MolDirection.SourcePose c d.policy strict p :=
  runM_classifies d strict parse (some 0) (fun P => ¬ ∃ p, P p) count_zero_iff

theorem runM_infinite :
    (runM d strict src).out = .infinite ↔
      Admitted d c ∧ ¬ Covered (MolDirection.SourcePose c d.policy strict) :=
  runM_classifies d strict parse none (fun P => ¬ Covered P) count_none_iff

theorem prepareM_admitted (h : Admitted d c) :
    ∃ cs : MolQuery.Rows (expanded c), (prepareM d strict src).out = .ready cs ∧
      ∀ p, Realizes cs p ↔ MolDirection.SourcePose c d.policy strict p := by
  have supported := (rows?_supported d strict c).mpr h.2
  obtain ⟨cs,eq⟩ := Option.isSome_iff_exists.mp supported
  refine ⟨cs,?_,rows?_pose d strict eq⟩
  rw [prepareM_ok d strict parse,graphM_out,if_pos ((d.compatible_iff _).mpr h.1),eq]
  rfl

omit parse in
theorem snapshot_predicate (s : MolQuery.Policy) (c : Cert) (strict : Bool) :
    MolDirection.SourcePose c (Plan.snapshot (expanded c) s).policy strict =
      MolDirection.SourcePose c s strict :=
  funext fun p => propext (Plan.snapshot_pose s c strict p)

omit d in
theorem runM_snapshot (s : MolQuery.Policy) (k : ℕ) :
    (runM (Plan.snapshot (expanded c) s) strict src).out = .finite k ↔
      MolDirection.Supported (expanded c) ∧ Representatives k (MolDirection.SourcePose c s strict) := by
  rw [runM_finite _ strict parse,snapshot_predicate]
  simp only [Admitted,Plan.snapshot_compatible,true_and]

assert_kernel_only prepareM_admitted
assert_kernel_only snapshot_predicate
assert_kernel_only runM_snapshot
assert_kernel_only runM_error
assert_kernel_only runM_mismatch
assert_kernel_only runM_unsupported
assert_kernel_only report_inj
assert_kernel_only runM_classifies
assert_kernel_only runM_finite
assert_kernel_only runM_zero
assert_kernel_only runM_infinite
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source
