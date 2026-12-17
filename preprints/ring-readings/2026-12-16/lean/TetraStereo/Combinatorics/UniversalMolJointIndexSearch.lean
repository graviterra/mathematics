import TetraStereo.Combinatorics.UniversalMolJointIndexSearchBound
import TetraStereo.Combinatorics.UniversalMolJointIndexSearchTest

/-!
# Exact work of searching for a common probe

Build the universal line condition once and scan the probe indices
in order. Only visited probes are charged. No range list is built.
For a finite family, the exact number of visited indices is the
returned index plus one, even if the syntactic bound is much larger.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Work HexagonCage.Runtime

variable (f : Graph)

private def searchM (g : Formula (Fin 3)) (k : ℕ) : ℕ → Meter ℕ
  | 0 => unitOp 0
  | n+1 => (probeTestM f k g).next fun yes =>
    if yes then unitOp k else searchM g (k+1) n

def searchCost (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => probeTestCost f k +
    (if accurate f k then 1 else searchCost (k+1) n) + 1

private theorem searchM_out (k n : ℕ) :
    (searchM f (lines f) k n).out = ((List.range' k n).find? (accurate f)).getD 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases h : accurate f k <;>
      simp [searchM,Meter.next,unitOp,h,ih,List.range']

private theorem searchM_steps (k n : ℕ) :
    (searchM f (lines f) k n).steps = searchCost f k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases h : accurate f k <;>
      simp only [searchM,Meter.next,unitOp,probeTestM_out,probeTestM_steps,h,ih,
        searchCost,Bool.false_eq_true,if_true,if_false]

def indexM : Meter ℕ :=
  (boundM f).next fun b => (linesM f).next fun g => searchM f g 0 (b+1)

def indexCost := boundCost f + (linesCost f + searchCost f 0 (bound f+1) + 1) + 1

@[simp] theorem indexM_out : (indexM f).out = index f := by
  simp only [indexM,Meter.next,boundM_out,linesM_out,searchM_out,index,List.range_eq_range']

theorem indexM_steps : (indexM f).steps = indexCost f := by
  simp only [indexM,Meter.next,boundM_out,boundM_steps,linesM_out,linesM_steps,
    searchM_steps,indexCost]

private theorem searchCost_hit {k n i : ℕ}
    (hit : (List.range' k n).find? (accurate f) = some i) :
    searchCost f k n = cells (List.range' k (i+1-k)) (probeTestCost f) := by
  induction n generalizing k with
  | zero => simp [List.range'] at hit
  | succ n ih =>
    cases h : accurate f k with
    | true =>
      have e : k = i := by simpa [List.range',h] using hit
      subst i
      rw [show k+1-k = 1 by omega]
      simp [searchCost,h,cells,List.range',Nat.add_comm]
    | false =>
      have tail : (List.range' (k+1) n).find? (accurate f) = some i := by
        simpa [List.range',h] using hit
      obtain ⟨j,_,eq⟩ := List.mem_range'.mp (List.mem_of_find?_eq_some tail)
      rw [searchCost,if_neg (by simp [h]),ih tail,
        show i+1-k = (i+1-(k+1))+1 by omega]
      simp only [cells,List.range',List.map_cons,List.sum_cons]
      omega

theorem indexCost_prefix {S : Family} (h : Covers f S) :
    indexCost f = boundCost f +
      (linesCost f + cells (List.range (index f+1)) (probeTestCost f) + 1) + 1 := by
  have hit := found h
  rw [List.range_eq_range'] at hit
  rw [indexCost,searchCost_hit f hit,Nat.sub_zero,List.range_eq_range']

assert_kernel_only indexM_out
assert_kernel_only indexM_steps
assert_kernel_only indexCost_prefix

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
