import TetraStereo.Combinatorics.UniversalMolMeterPairs

/-!
# Metered tetrahedral frame processing on a materialized graph

An atom table lookup visits i+1 list heads. Looking up a recorded order
visits at most i+1 cells, including a possible failed end test. Missing
orders require one additional full bond scan. At a mark, matching a
four-element list inspects at most five cells and checks four indices.
That fixed template and the at-most-one-cell append are unit operations.
The eager gather charges even a suffix skipped by the option monad.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMeter
open OneCenter HexagonCage.Runtime MolQuery
open private MolFrame.handRow MolFrame.atSite MolFrame.gather from TetraStereo.Combinatorics.UniversalMolFrame

variable (m : RawMolecule)

def neighborsM (i : Fin m.atomCount) : Meter (List ℕ) :=
  let order : Meter (Option (List ℕ)) :=
    ⟨m.neighborOrder[i.val]?, min i.val m.neighborOrder.length + 1⟩
  order.next fun x =>
    match x with
    | some row => unitOp row
    | none =>
      ⟨m.bonds.filterMap fun bond =>
        if bond.source == i.val then some bond.target
        else if bond.target == i.val then some bond.source
        else none, cells m.bonds (fun _ => 1)⟩

theorem neighbors_out (i : Fin m.atomCount) :
    (neighborsM m i).out = m.writtenNeighbors i := by
  simp only [neighborsM,Meter.next,RawMolecule.writtenNeighbors]
  cases m.neighborOrder[i.val]? <;> rfl

theorem neighbors_steps (i : Fin m.atomCount) :
    (neighborsM m i).steps ≤ m.atomCount + loop m.bonds.length 1 + 1 := by
  simp only [neighborsM,Meter.next]
  have a := i.isLt
  cases m.neighborOrder[i.val]? <;> simp only [unitOp,cells_const,loop] <;> omega

def siteM (i : Fin m.atomCount) : Meter (Option (Rows m)) :=
  (Meter.mk (MolFrame.mark m i) (i.val+1)).next fun x =>
    match x with
    | none => unitOp (some [])
    | some t => (neighborsM m i).localOp (MolFrame.handRow m.atomCount (MolFrame.sense t))

private theorem site_out (i : Fin m.atomCount) :
    (siteM m i).out = MolFrame.atSite m i := by
  simp only [siteM,Meter.next,MolFrame.atSite]
  cases MolFrame.mark m i <;> simp only [Meter.localOp,neighbors_out,unitOp]

def siteCost (n e : ℕ) := n + (n + loop e 1 + 1 + 1) + 1

theorem site_steps (i : Fin m.atomCount) :
    (siteM m i).steps ≤ siteCost m.atomCount m.bonds.length := by
  have a := i.isLt
  have b := neighbors_steps m i
  simp only [siteM,Meter.next,siteCost]
  cases MolFrame.mark m i <;> simp only [unitOp,Meter.localOp] <;> omega

def gatherM : List (Fin m.atomCount) → Meter (Option (Rows m))
  | [] => unitOp (some [])
  | i :: is => (siteM m i).both (gatherM is) fun r t => do
      let row ← r
      let tail ← t
      return row ++ tail

private theorem gather_out (xs : List (Fin m.atomCount)) :
    (gatherM m xs).out = MolFrame.gather (MolFrame.atSite m) xs := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [gatherM,Meter.both,site_out,ih,MolFrame.gather]

theorem gather_steps (xs : List (Fin m.atomCount)) :
    (gatherM m xs).steps = cells xs (fun i => (siteM m i).steps) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [gatherM,Meter.both,ih,cells,List.map_cons,List.sum_cons]
    omega

def marked (i : Fin m.atomCount) : ℕ := if (MolFrame.mark m i).isSome then 1 else 0

def count := ((List.finRange m.atomCount).map (marked m)).sum

private theorem site_length {i : Fin m.atomCount} {r : Rows m}
    (h : MolFrame.atSite m i = some r) : r.length = marked m i := by
  unfold MolFrame.atSite at h
  unfold marked
  cases e : MolFrame.mark m i with
  | none => simp [e] at h; subst r; rfl
  | some t =>
    rw [e] at h
    simp only [MolFrame.handRow] at h
    split at h
    · split at h
      · cases h; rfl
      · contradiction
    · contradiction

private theorem gather_length (xs : List (Fin m.atomCount)) {r : Rows m}
    (h : MolFrame.gather (MolFrame.atSite m) xs = some r) :
    r.length = (xs.map (marked m)).sum := by
  induction xs generalizing r with
  | nil => simp [MolFrame.gather] at h; subst r; rfl
  | cons i is ih =>
    rw [MolFrame.gather] at h
    cases e : MolFrame.atSite m i with
    | none => rw [e] at h; contradiction
    | some v =>
      cases t : MolFrame.gather (MolFrame.atSite m) is with
      | none => simp [e,t] at h
      | some w =>
        simp [e,t] at h
        subst r
        rw [List.length_append,List.map_cons,List.sum_cons,site_length m e,ih t]

def framesM := gatherM m (List.finRange m.atomCount)

theorem frames_out : (framesM m).out = MolFrame.compile? m := gather_out _ _

theorem frames_steps :
    (framesM m).steps ≤ loop m.atomCount (siteCost m.atomCount m.bonds.length) := by
  rw [framesM,gather_steps]
  exact cells_le List.length_finRange.le (fun i _ => site_steps m i)

theorem frames_length {r : Rows m} (h : MolFrame.compile? m = some r) :
    r.length = count m := gather_length _ _ h

theorem count_le : count m ≤ m.atomCount := by
  have aux (xs : List (Fin m.atomCount)) : (xs.map (marked m)).sum ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,marked]
      split <;> omega
  simpa using aux (List.finRange m.atomCount)

assert_kernel_only neighbors_out
assert_kernel_only neighbors_steps
assert_kernel_only site_steps
assert_kernel_only gather_steps
assert_kernel_only frames_out
assert_kernel_only frames_steps
assert_kernel_only frames_length
assert_kernel_only count_le

end TetraStereo.Combinatorics.UniversalStereo.MolMeter
