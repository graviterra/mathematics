import TetraStereo.Combinatorics.UniversalMolFinishAdmission

/-!
# Source introduction provenance in the arithmetic RAM

A recorded predecessor must be older, be the source of a directed edge,
and come first in the written order. Missing per-site order records
fall back to a separate bond-list scan. No assumption on the contents
of the metadata or the width of a neighbor row enters this bound.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
open OneCenter HexagonCage.Runtime

variable (m : RawMolecule)

def orderM (i : ℕ) : Meter (List ℕ) :=
  (Meter.mk m.neighborOrder[i]? (min i m.neighborOrder.length + 1)).next fun
  | some row => unitOp row
  | none =>
    ⟨m.bonds.filterMap fun b =>
      if b.source == i then some b.target
      else if b.target == i then some b.source
      else none, cells m.bonds (fun _ => 1)⟩

theorem orderM_out (i : ℕ) : (orderM m i).out = m.writtenNeighbors i := by
  simp only [orderM,Meter.next,RawMolecule.writtenNeighbors]
  cases m.neighborOrder[i]? <;> rfl

theorem orderM_steps (i : ℕ) (n : ℕ) (hi : i < n) (hb : m.bonds.length ≤ n) :
    (orderM m i).steps ≤ n + loop n 1 + 1 := by
  simp only [orderM,Meter.next]
  cases m.neighborOrder[i]? <;> simp only [unitOp,cells_const,loop] <;> omega

def predecessorM (i : ℕ) : Meter Bool :=
  (Meter.mk m.introductionPredecessors[i]? (min i m.introductionPredecessors.length + 1)).next fun
  | none => unitOp false
  | some none => unitOp true
  | some (some a) =>
    (forAny m.bonds fun b => unitOp (b.source == a && b.target == i)).both (orderM m i)
      fun edge row => decide (a < i) && edge && (row.head? == some a)

def parentCost (n : ℕ) := n + (loop n 1 + (n + loop n 1 + 1) + 1) + 1

theorem predecessorM_steps (i : ℕ) (n : ℕ) (hi : i < n) (hb : m.bonds.length ≤ n) :
    (predecessorM m i).steps ≤ parentCost n := by
  have ho := orderM_steps m i n hi hb
  simp only [predecessorM,Meter.next,parentCost]
  cases m.introductionPredecessors[i]? with
  | none => simp only [unitOp]; omega
  | some a =>
    cases a with
    | none => simp only [unitOp]; omega
    | some a =>
      simp only [Meter.both,forAny,unitOp,cells_const,loop] at *
      omega

/-- Count once and share both lengths across checks. -/
def countPairM :=
  (countM m.atoms).both (countM m.introductionPredecessors) Prod.mk

def prefixM (ab : ℕ × ℕ) : Meter Bool :=
  (Meter.mk (List.range ab.2) (ab.2+1)).next fun ids =>
    (forAll ids (predecessorM m)).localOp fun ok => decide (ab.2 ≤ ab.1) && ok

def introM := (countPairM m).next (prefixM m)

def provenanceM := (countPairM m).next fun ab =>
  (prefixM m ab).localOp fun ok => decide (ab.2 = ab.1) && ok

theorem prefixM_out :
    (prefixM m (countPairM m).out).out = m.introductionPredecessorsValid? := by
  simp only [prefixM,countPairM,countM,Meter.both,Meter.next,Meter.localOp,forAll,
    RawMolecule.introductionPredecessorsValid?,RawMolecule.atomCount]
  congr 2
  funext i
  simp only [predecessorM,Meter.next,Meter.both,forAny,unitOp,orderM_out]
  cases m.introductionPredecessors[i]? with
  | none => rfl
  | some a => cases a <;> rfl

theorem introM_out : (introM m).out = m.introductionPredecessorsValid? :=
  prefixM_out m

theorem provenanceM_out : (provenanceM m).out = m.parserIntroductionValid? := by
  simp only [provenanceM,Meter.next,Meter.localOp,prefixM_out]
  rfl

def prefixCost (n : ℕ) := n+1 + (loop n (parentCost n) + 1) + 1

def introCost (n : ℕ) := (n+1 + (n+1) + 1) + prefixCost n + 1

variable (n : ℕ) (ha : m.atoms.length ≤ n) (hb : m.bonds.length ≤ n)
    (hp : m.introductionPredecessors.length ≤ n)

include hb hp in
theorem prefixM_steps :
    (prefixM m (countPairM m).out).steps ≤ prefixCost n := by
  simp only [prefixM,countPairM,countM,Meter.both,Meter.next,Meter.localOp,forAll,prefixCost]
  have h : (List.range m.introductionPredecessors.length).length ≤ n := by simpa
  apply Nat.add_le_add_right
  apply Nat.add_le_add (Nat.succ_le_succ hp)
  apply Nat.add_le_add_right
  apply cells_le h
  exact fun i hi => predecessorM_steps m i n (lt_of_lt_of_le (List.mem_range.mp hi) hp) hb

include ha hb hp in
theorem introM_steps : (introM m).steps ≤ introCost n := by
  have h := prefixM_steps m n hb hp
  simp only [introM,Meter.next,introCost,countPairM,Meter.both,countM] at *
  omega

theorem provenanceM_steps_eq : (provenanceM m).steps = (introM m).steps + 1 := by
  simp only [provenanceM,introM,Meter.next,Meter.localOp]
  omega

include ha hb hp in
theorem provenanceM_steps : (provenanceM m).steps ≤ introCost n + 1 := by
  rw [provenanceM_steps_eq]
  exact Nat.succ_le_succ (introM_steps m n ha hb hp)

assert_kernel_only orderM_out
assert_kernel_only orderM_steps
assert_kernel_only predecessorM_steps
assert_kernel_only prefixM_out
assert_kernel_only prefixM_steps
assert_kernel_only introM_out
assert_kernel_only introM_steps
assert_kernel_only provenanceM_out
assert_kernel_only provenanceM_steps_eq
assert_kernel_only provenanceM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
