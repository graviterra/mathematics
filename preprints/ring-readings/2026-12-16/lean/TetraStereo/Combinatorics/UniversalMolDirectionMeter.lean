import TetraStereo.Combinatorics.UniversalMolDirectionQuery
import TetraStereo.Combinatorics.UniversalMolDirectionCompileMeter
import TetraStereo.Combinatorics.UniversalMolGuardSparseMeter
import TetraStereo.Combinatorics.UniversalMolMeter
import TetraStereo.Combinatorics.UniversalMolMeterSize

/-!
# Directional graph queries through the spatial backend

Start with the expanded graph, a materialized list of extra constraints
and a pair policy costing k per call. Build the index vector and charge
both the tetrahedral and directional scans even on rejection. Rejection
skips all pair calls, strict guards and spatial work. In strict mode the
sparse guard compiler pays separately for its own index vector. All four
left-copy appends are charged. The backend receives the actual row list.

This eager arithmetic RAM model counts coordinate supply as word lookup.
The link to the source run identifies its output after certified parsing.
Parsing, expansion, preparing extra rows and the policy, and arithmetic
bit complexity are outside this bound.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection
open OneCenter HexagonCage.Runtime Universal.Work
open MolQuery (Report Rows Cert Policy Supply expanded restrictTo)

variable (m : RawMolecule) (law : MolPairs.Law) (k : ℕ) (extra : Rows m) (strict : Bool)

private def readyM : Meter (Option (Rows m × Rows m)) :=
  ((MolMeter.indicesM m).next (MolMeter.gatherM m)).both (compileM m) fun fs ds => do
    return (← fs, ← ds)

def readyCost (n e : ℕ) :=
  (loop n 1 + loop n 1 + loop n (MolMeter.siteCost n e) + 1) + compileCost e + 1

private theorem ready_out :
    (readyM m).out = (do return (← MolFrame.compile? m, ← compile? m)) := by
  change (do return ((← (MolMeter.framesM m).out), (← (compileM m).out))) = _
  rw [MolMeter.frames_out,compile_out]

private theorem ready_steps :
    (readyM m).steps ≤ readyCost m.atomCount m.bonds.length := by
  simp only [readyM,Meter.both,Meter.next,MolMeter.indicesM,cells_const,readyCost]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (MolMeter.frames_steps m) _) _) (compile_steps m)) _

private def guardM : Meter (Rows m) :=
  (unitOp strict).next fun flag => if flag then MolGuard.sparseRowsM m else unitOp []

private def guardCost (n e h : ℕ) (flag : Bool) :=
  1 + (if flag then MolGuard.sparseRowsCost n e h else 1) + 1

private def guardLength (n h : ℕ) (flag : Bool) := if flag then h * (n + h) else 0

private theorem guard_out : (guardM m strict).out = guardRows m strict := by
  cases strict <;> rfl

private theorem guard_steps :
    (guardM m strict).steps ≤
      guardCost m.atomCount m.bonds.length (MolGuard.edges m).length strict := by
  cases strict
  · exact le_rfl
  · exact Nat.add_le_add_right (Nat.add_le_add_left (MolGuard.sparseRowsM_steps m) 1) 1

private theorem guard_length :
    (guardRows m strict).length ≤ guardLength m.atomCount (MolGuard.edges m).length strict := by
  cases strict
  · exact le_rfl
  · exact MolGuard.sparseRows_length m

private def assembleM (fs ds : Rows m) : Meter (Option (Rows m)) :=
  (HexagonCage.Runtime.append (MolMeter.pairsM m law k)
    (HexagonCage.Runtime.append (unitOp fs)
      (HexagonCage.Runtime.append (unitOp ds)
        (HexagonCage.Runtime.append (guardM m strict) (unitOp extra))))).localOp some

def buildM : Meter (Option (Rows m)) :=
  (readyM m).next fun
    | none => unitOp none
    | some (fs,ds) => assembleM m law k extra strict fs ds

private def assemblyCost (n e h price : ℕ) (flag : Bool) :=
  MolMeter.pairsCost n e price +
    (1 + (1 + (guardCost n e h flag + 1 + guardLength n h flag + 1) + 3*e + 1) + n + 1) +
    n.choose 2 + 1 + 1

/-- n counts atoms, e bond records and h distinct undirected edges. -/
def buildCost (n e h price : ℕ) (flag : Bool) :=
  readyCost n e + assemblyCost n e h price flag + 1

def rowBound (n e h a : ℕ) (flag : Bool) :=
  n.choose 2 + n + 3*e + guardLength n h flag + a

theorem build_out :
    (buildM m law k extra strict).out = build? m law extra strict := by
  simp only [buildM,Meter.next,ready_out,build?]
  cases MolFrame.compile? m <;> cases compile? m <;>
    simp [unitOp,assembleM,Meter.localOp,HexagonCage.Runtime.append,MolMeter.pairs_out,guard_out]

private theorem assembly_steps (fs ds : Rows m) (h : (readyM m).out = some (fs,ds)) :
    (assembleM m law k extra strict fs ds).steps ≤
      assemblyCost m.atomCount m.bonds.length (MolGuard.edges m).length k strict := by
  rw [ready_out] at h
  cases a : MolFrame.compile? m <;> cases b : compile? m <;> simp [a,b] at h
  obtain ⟨rfl,rfl⟩ := h
  simp only [assembleM,Meter.localOp,HexagonCage.Runtime.append,unitOp,guard_out,
    MolMeter.pairs_steps,MolMeter.pairs_out,MolMeter.pairs_length,MolMeter.frames_length m a,
    assemblyCost]
  have := MolMeter.count_le m
  have := compile_length m b
  have := guard_steps m strict
  have := guard_length m strict
  omega

theorem build_steps :
    (buildM m law k extra strict).steps ≤
      buildCost m.atomCount m.bonds.length (MolGuard.edges m).length k strict := by
  simp only [buildM,Meter.next,buildCost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (ready_steps m)
  cases h : (readyM m).out with
  | none => simp only [unitOp,assemblyCost]; omega
  | some p =>
    rcases p with ⟨fs,ds⟩
    exact assembly_steps m law k extra strict fs ds h

theorem rows_bound {cs : Rows m} (h : build? m law extra strict = some cs) :
    cs.length ≤
      rowBound m.atomCount m.bonds.length (MolGuard.edges m).length extra.length strict := by
  unfold build? at h
  cases a : MolFrame.compile? m <;> cases b : compile? m <;> simp [a,b] at h
  subst cs
  simp only [List.length_append,MolMeter.pairs_length,MolMeter.frames_length m a,rowBound]
  have := MolMeter.count_le m
  have := compile_length m b
  have := guard_length m strict
  omega

def runM (q : Option (Report m)) :=
  (buildM m law k extra strict).next (MolMeter.finishM m q)

def budget (q : Option (Report m)) :=
  buildCost m.atomCount m.bonds.length (MolGuard.edges m).length k strict +
    MolMeter.finishCost m q (build? m law extra strict) + 1

theorem run_out (q : Option (Report m)) :
    (runM m law k extra strict q).out = query m law extra strict q := by
  simp only [runM,Meter.next,build_out,query]
  cases q <;> cases build? m law extra strict <;>
    simp [MolMeter.finishM,Meter.localOp,stereoSolveM_out,stereoCheckM_out,unitOp]

theorem run_steps (q : Option (Report m)) :
    (runM m law k extra strict q).steps ≤ budget m law k extra strict q := by
  simp only [runM,Meter.next,build_out,budget]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (build_steps m law k extra strict)
  cases h : build? m law extra strict with
  | none => exact le_rfl
  | some cs =>
    cases q with
    | none =>
      exact Nat.add_le_add_right
        (stereoSolveM_spec (List.finRange m.atomCount) cs (fun _ => List.mem_finRange _)).2 1
    | some r =>
      exact Nat.add_le_add_right
        (stereoCheckM_spec (List.finRange m.atomCount) cs r (fun _ => List.mem_finRange _)).2 1

private theorem ready_present :
    (readyM m).out.isSome = (build? m law extra strict).isSome := by
  rw [ready_out,build?]
  cases MolFrame.compile? m <;> cases compile? m <;> rfl

/-- On rejection the bound is independent of the pair policy, guards,
extra rows and choice of spatial backend. -/
theorem rejection_bound (q : Option (Report m)) (bad : build? m law extra strict = none) :
    (runM m law k extra strict q).steps ≤ readyCost m.atomCount m.bonds.length + 4 := by
  have r := ready_present m law extra strict
  rw [bad] at r
  simp only [runM,Meter.next,build_out,bad,MolMeter.finishM]
  simp only [buildM,Meter.next]
  cases h : (readyM m).out with
  | none =>
    have := ready_steps m
    simp only [unitOp]
    omega
  | some p => rw [h] at r; contradiction

/-- The marginal cost of one extra unit per policy call counts exactly
the unordered atom pairs on admitted inputs, and vanishes on rejection. -/
theorem policy_calls (q : Option (Report m)) :
    (runM m law (k+1) extra strict q).steps =
    (runM m law k extra strict q).steps +
      (if (build? m law extra strict).isSome then m.atomCount.choose 2 else 0) := by
  simp only [runM,Meter.next,build_out,← ready_present]
  simp only [buildM,Meter.next]
  cases h : (readyM m).out with
  | none => rfl
  | some p =>
    rcases p with ⟨fs,ds⟩
    simp only [assembleM,Meter.localOp,HexagonCage.Runtime.append,
      MolMeter.pairs_out,MolMeter.policy_calls,Option.isSome_some,if_true]
    omega

/-- The work of real elimination depends on the actual generated formula. -/
theorem solve_bound {cs : Rows m} (h : build? m law extra strict = some cs) :
    (runM m law k extra strict none).steps ≤
      buildCost m.atomCount m.bonds.length (MolGuard.edges m).length k strict +
      11*m.atomCount^2 + 15*m.atomCount + 117*cs.length + 8 +
      work (coordinates (List.finRange m.atomCount)) (compile (List.finRange m.atomCount) cs) := by
  apply (run_steps m law k extra strict none).trans
  rw [budget,h,MolMeter.finishCost,stereoSolveCost_eq,List.length_finRange]
  exact le_of_eq (by ring)

def checkerCost (n e h price a : ℕ) (flag : Bool) :=
  buildCost n e h price flag + 26*n^2 + 6*n + 3906 * rowBound n e h a flag + 9

/-- A size-only bound for rational reports, also covering rejected inputs. -/
theorem checker (r : Report m) :
    (runM m law k extra strict (some r)).steps ≤
      checkerCost m.atomCount m.bonds.length (MolGuard.edges m).length k extra.length strict := by
  apply (run_steps m law k extra strict (some r)).trans
  unfold budget checkerCost
  cases h : build? m law extra strict with
  | none => rw [MolMeter.finishCost]; omega
  | some cs =>
    rw [MolMeter.finishCost,stereoCheckCost_eq,List.length_finRange]
    have a := MolMeter.compiled_size (List.finRange m.atomCount) cs
    rw [List.length_finRange] at a
    have := rows_bound m law extra strict h
    omega

theorem source_meter {src : String} {c : Cert}
    (parse : parseAndNormalizeOpenSMILESCertified src = .ok c)
    (spec : Policy) (report : Option Supply) :
    let g := expanded c
    let q := report.map (restrictTo g)
    let result := runM g (spec.law g) k (spec.extra g) strict q
    run src spec report strict = .ok result.out ∧
      result.steps ≤ budget g (spec.law g) k (spec.extra g) strict q := by
  refine ⟨?_,run_steps ..⟩
  unfold run
  rw [parse]
  dsimp only
  rw [run_out]

assert_kernel_only build_out
assert_kernel_only build_steps
assert_kernel_only rows_bound
assert_kernel_only run_out
assert_kernel_only run_steps
assert_kernel_only rejection_bound
assert_kernel_only policy_calls
assert_kernel_only solve_bound
assert_kernel_only checker
assert_kernel_only source_meter
end TetraStereo.Combinatorics.UniversalStereo.MolDirection
