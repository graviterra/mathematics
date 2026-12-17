import TetraStereo.Combinatorics.UniversalMolMeterFrames

/-!
# Graph-to-row cost, including failure

The arithmetic RAM stores the atom count and one shared index vector
for all row scans and the backend. We charge one complete atom scan to
obtain the count and one complete pass to generate its indices. The
caller supplies a materialized molecule, pair policy and extra rows by
reference. No policy is called when unsupported input is rejected.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMeter
open OneCenter HexagonCage.Runtime MolQuery

variable (m : RawMolecule) (law : MolPairs.Law) (k : ℕ) (extra : Rows m)

def indicesM : Meter (List (Fin m.atomCount)) :=
  ⟨List.finRange m.atomCount, cells m.atoms (fun _ => 1) + loop m.atomCount 1⟩

def inspectM :=
  (forAll m.bonds (fun b => unitOp b.kind.directional?.isNone)).both
    ((indicesM m).next (gatherM m)) fun plainOk fs => if plainOk then fs else none

def inspectCost (n e : ℕ) :=
  loop e 1 + (loop n 1 + loop n 1 + loop n (siteCost n e) + 1) + 1

theorem inspect_out :
    (inspectM m).out = if plain m then MolFrame.compile? m else none := by
  change (if plain m then (framesM m).out else none) = _
  rw [frames_out]

theorem inspect_steps :
    (inspectM m).steps ≤ inspectCost m.atomCount m.bonds.length := by
  simp only [inspectM,Meter.both,forAll,unitOp,cells_const,indicesM,Meter.next]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left (frames_steps m) _) _) _) _

/-- Left-copy append for the two joins. The tail of extra rows is shared. -/
def buildM :=
  (inspectM m).next fun fs =>
    match fs with
    | none => unitOp none
    | some rows =>
      ((HexagonCage.Runtime.append (pairsM m law k)
        (HexagonCage.Runtime.append (unitOp rows) (unitOp extra))).localOp some)

def joinCost (n e h k : ℕ) := pairsCost n e k + (1 + 1 + h + 1) + n.choose 2 + 1 + 1

def buildCost (n e k : ℕ) := inspectCost n e + joinCost n e n k + 1

theorem build_out : (buildM m law k extra).out = build? m law extra := by
  simp only [buildM,Meter.next,inspect_out,build?]
  cases plain m <;> cases MolFrame.compile? m <;>
    simp [unitOp,Meter.localOp,HexagonCage.Runtime.append,pairs_out]

theorem rows_length {rows : Rows m} (h : build? m law extra = some rows) :
    rows.length = m.atomCount.choose 2 + count m + extra.length := by
  unfold build? at h
  split at h
  · cases e : MolFrame.compile? m with
    | none => simp [e] at h
    | some fs =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst rows
      simp only [List.length_append,pairs_length,frames_length m e]
  · contradiction

private theorem support {fs : Rows m} (ok : (inspectM m).out = some fs) :
    MolFrame.compile? m = some fs := by
  rw [inspect_out] at ok
  split at ok
  · exact ok
  · contradiction

theorem exact_cost :
    (buildM m law k extra).steps =
    (inspectM m).steps +
      (if (inspectM m).out.isSome then joinCost m.atomCount m.bonds.length (count m) k
       else 1) + 1 := by
  simp only [buildM,Meter.next]
  cases h : (inspectM m).out with
  | none => rfl
  | some fs =>
    simp only [Meter.localOp,HexagonCage.Runtime.append,pairs_steps,pairs_out,pairs_length,
      unitOp,frames_length m (support m h),Option.isSome_some,if_true,joinCost]

theorem build_steps :
    (buildM m law k extra).steps ≤ buildCost m.atomCount m.bonds.length k := by
  rw [exact_cost,buildCost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (inspect_steps m)
  unfold joinCost
  have := count_le m
  split <;> omega

/-- The difference in work per extra unit of pair policy price counts
actual invocations. This includes unsupported graphs with no invocations. -/
theorem calls (exact : m.WrittenNeighborExact) :
    (buildM m law (k+1) extra).steps = (buildM m law k extra).steps +
      (if (build? m law extra).isSome then m.atomCount.choose 2 else 0) ∧
    ((build? m law extra).isSome = true ↔ Supported m) := by
  refine ⟨?_,build_iff m law extra exact⟩
  have status : (build? m law extra).isSome = (inspectM m).out.isSome := by
    rw [build?,inspect_out]
    cases plain m <;> cases MolFrame.compile? m <;> rfl
  rw [exact_cost,exact_cost,status]
  split
  · unfold joinCost pairsCost pairCost
    ring
  · omega

assert_kernel_only inspect_out
assert_kernel_only inspect_steps
assert_kernel_only build_out
assert_kernel_only rows_length
assert_kernel_only exact_cost
assert_kernel_only build_steps
assert_kernel_only calls

end TetraStereo.Combinatorics.UniversalStereo.MolMeter
