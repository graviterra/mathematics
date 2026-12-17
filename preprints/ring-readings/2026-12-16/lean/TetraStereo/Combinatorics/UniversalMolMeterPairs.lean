import TetraStereo.Combinatorics.UniversalMolQuery
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact preprocessing work for the molecular pair table

Use the eager arithmetic RAM semantics of HexagonRuntimeMeter. Each
directed order scans every bond. For each unordered atom pair the two
directed orders are computed once and shared with the pair policy and
constraint constructor. The parameter k charges each invocation of the
user's pair policy. Its implementation must be accounted for separately
if k is only a cost per call rather than a calibrated time budget.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMeter
open OneCenter HexagonCage.Runtime MolQuery

def above {n : ℕ} (i : Fin n) := (List.finRange n).filter fun j => decide (i < j)

/-- Exactly one invocation for each unordered pair, loops excluded. -/
theorem triangle (n : ℕ) :
    ((List.finRange n).map fun i => (above i).length).sum = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have head : (above (0 : Fin (n+1))).length = n := by
      simp [above,List.finRange_succ,List.filter_map,Function.comp_def]
    have tail (i : Fin n) : (above i.succ).length = (above i).length := by
      simp [above,List.finRange_succ,List.filter_map,Function.comp_def]
    rw [List.finRange_succ,List.map_cons,List.sum_cons,head,List.map_map]
    simp only [Function.comp_def,tail,ih,Nat.choose_succ_succ,Nat.choose_one_right]

variable (m : RawMolecule) (law : MolPairs.Law) (k : ℕ)

def directedM (u v : ℕ) : Meter ℕ :=
  ⟨m.directedBondOrder u v, cells m.bonds (fun _ => 1)⟩

def orderM (u v : ℕ) :=
  (directedM m u v).both (directedM m v u) fun a b => if u = v then 0 else max a b

def pairM (i j : Fin m.atomCount) : Meter (Constraint (Fin m.atomCount)) :=
  (orderM m i j).next fun o =>
    (Meter.mk (law i j o) k).localOp fun band =>
      if o = 0 then .nonbond i j band else .bond i j band

def pairCost (e k : ℕ) := loop e 1 + loop e 1 + 1 + (k + 1) + 1

theorem pair_out (i j : Fin m.atomCount) :
    (pairM m law k i j).out = MolPairs.pair m law i j := rfl

theorem pair_steps (i j : Fin m.atomCount) :
    (pairM m law k i j).steps = pairCost m.bonds.length k := by
  simp only [pairM,Meter.next,Meter.localOp,orderM,Meter.both,directedM,cells_const,pairCost]

def lineM (i : Fin m.atomCount) :=
  (select (List.finRange m.atomCount) fun j => unitOp (decide (i < j))).next fun js =>
    emit js (pairM m law k i)

def pairsM := concatMap (List.finRange m.atomCount) (lineM m law k)

def pairsCost (n e k : ℕ) := loop n (loop n 1 + 2) + n.choose 2 * (pairCost e k + 2)

theorem pairs_out : (pairsM m law k).out = MolPairs.constraints m law := rfl

theorem pairs_length :
    (MolPairs.constraints m law).length = m.atomCount.choose 2 := by
  rw [MolPairs.constraints,List.length_flatMap]
  simpa only [Function.comp_def,List.length_map,above] using triangle m.atomCount

private theorem lines (i : Fin m.atomCount) :
    (lineM m law k i).steps + (lineM m law k i).out.length =
      loop m.atomCount 1 + 2 + (above i).length * (pairCost m.bonds.length k + 2) := by
  simp only [lineM,Meter.next,emit,select,unitOp,pair_steps,cells_const,
    List.length_finRange,List.length_map,above,loop]
  ring

private theorem linear {I : Type} (xs : List I) (a b : ℕ) (f : I → ℕ) :
    cells xs (fun i => a + f i * b) = loop xs.length a + (xs.map f).sum * b := by
  unfold cells loop
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [← add_assoc,add_comm 1 (a + f i * b + 1),add_assoc (a + f i * b + 1),ih]
    ring

theorem pairs_steps :
    (pairsM m law k).steps = pairsCost m.atomCount m.bonds.length k := by
  simp only [pairsM,concatMap,lines,linear,List.length_finRange,triangle,pairsCost]

/-- Increasing the callback charge by one increases the cost by exactly
the number of unordered pairs, even on graphs with no bonds. -/
theorem policy_calls :
    (pairsM m law (k+1)).steps = (pairsM m law k).steps + m.atomCount.choose 2 := by
  rw [pairs_steps,pairs_steps]
  unfold pairsCost pairCost
  ring

assert_kernel_only triangle
assert_kernel_only pair_out
assert_kernel_only pair_steps
assert_kernel_only pairs_out
assert_kernel_only pairs_length
assert_kernel_only pairs_steps
assert_kernel_only policy_calls

end TetraStereo.Combinatorics.UniversalStereo.MolMeter
