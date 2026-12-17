import TetraStereo.Combinatorics.UniversalMolMeterBuild
import TetraStereo.Combinatorics.UniversalMolInput

/-!
# Cost from materialized molecular graph through the spatial decision

This model starts with the expanded graph, already constructed extra
rows and a pair policy priced at k units per invocation. All atoms,
bond records and written orders are lists. Coordinate supply is RAM
lookup. The source theorem identifies the answer after a successful
parse. Its price excludes parsing, hydrogen materialization, creation
of the policy and extra rows, and bit complexity of exact arithmetic.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMeter
open OneCenter HexagonCage.Runtime MolQuery Universal.Work

theorem polynomial (n e k : ℕ) :
    buildCost n e k = 4*n^2 + 2*n*e + 14*n + 2*e + 13 + n.choose 2 * (4*e+k+8) := by
  unfold buildCost inspectCost joinCost pairsCost pairCost siteCost loop
  ring

variable (m : RawMolecule) (law : MolPairs.Law) (k : ℕ) (extra : Rows m)

def finishM (q : Option (Report m)) : Option (Rows m) → Meter (Option Bool)
  | none => unitOp none
  | some rows =>
    let ids := List.finRange m.atomCount
    match q with
    | none => (stereoSolveM ids rows).localOp some
    | some r => (stereoCheckM ids rows r).localOp some

def runM (q : Option (Report m)) := (buildM m law k extra).next (finishM m q)

def finishCost (q : Option (Report m)) : Option (Rows m) → ℕ
  | none => 1
  | some rows =>
    let ids := List.finRange m.atomCount
    match q with
    | none => stereoSolveCost ids rows + 1
    | some _ => stereoCheckCost ids rows + 1

def budget (q : Option (Report m)) :=
  buildCost m.atomCount m.bonds.length k + finishCost m q (build? m law extra) + 1

theorem run_out (q : Option (Report m)) :
    (runM m law k extra q).out =
    match q with
    | none => solve? m law extra
    | some r => check? m law extra r := by
  simp only [runM,Meter.next,build_out,solve?,check?]
  cases q <;> cases build? m law extra <;>
    simp [finishM,Meter.localOp,stereoSolveM_out,stereoCheckM_out,unitOp]

theorem run_steps (q : Option (Report m)) :
    (runM m law k extra q).steps ≤ budget m law k extra q := by
  simp only [runM,Meter.next,build_out,budget]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (build_steps m law k extra)
  cases h : build? m law extra with
  | none => exact le_rfl
  | some rows =>
    cases q with
    | none =>
      exact Nat.add_le_add_right
        (stereoSolveM_spec (List.finRange m.atomCount) rows (fun _ => List.mem_finRange _)).2 1
    | some r =>
      exact Nat.add_le_add_right
        (stereoCheckM_spec (List.finRange m.atomCount) rows r (fun _ => List.mem_finRange _)).2 1

/-- The extra term is the backend's actual real-elimination work function. -/
theorem solve_bound {rows : Rows m} (h : build? m law extra = some rows) :
    (runM m law k extra none).steps ≤
      buildCost m.atomCount m.bonds.length k + 11*m.atomCount^2 + 15*m.atomCount +
      117*(m.atomCount.choose 2 + count m + extra.length) + 8 +
      work (coordinates (List.finRange m.atomCount)) (compile (List.finRange m.atomCount) rows) := by
  apply (run_steps m law k extra none).trans
  rw [budget,h,finishCost,stereoSolveCost_eq,List.length_finRange,rows_length m law extra h]
  exact le_of_eq (by ring)

/-- The checker pays for evaluation of the compiled formula once. -/
theorem check_bound (r : Report m) {rows : Rows m} (h : build? m law extra = some rows) :
    (runM m law k extra (some r)).steps ≤
      buildCost m.atomCount m.bonds.length k + 11*m.atomCount^2 + 4*m.atomCount +
      117*(m.atomCount.choose 2 + count m + extra.length) + 6 +
      formulaNodes (compile (List.finRange m.atomCount) rows) := by
  apply (run_steps m law k extra (some r)).trans
  rw [budget,h,finishCost,stereoCheckCost_eq,List.length_finRange,rows_length m law extra h]
  exact le_of_eq (by ring)

/-- Once the graph is materialized this same metered run handles
supported decisions, witness checks and unsupported inputs. -/
theorem source {src : String} {c : Cert} (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
    (spec : Policy) (report : Option Supply) :
    let g := expanded c
    let request := report.map (restrictTo g)
    let result := runM g (spec.law g) k (spec.extra g) request
    run src spec report = .ok result.out ∧
    result.steps ≤ budget g (spec.law g) k (spec.extra g) request := by
  refine ⟨?_,run_steps ..⟩
  unfold run
  rw [parse]
  dsimp only
  rw [run_out]
  cases report <;> rfl

assert_kernel_only polynomial
assert_kernel_only run_out
assert_kernel_only run_steps
assert_kernel_only solve_bound
assert_kernel_only check_bound
assert_kernel_only source

end TetraStereo.Combinatorics.UniversalStereo.MolMeter
