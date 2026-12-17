import TetraStereo.Combinatorics.UniversalMolJointChord

/-!
# Enumerating ordered triangle views and distinct unordered targets

The view scan includes repetitions and collinear triples. The local
equation test can discard zero scales. For target distances only the
increasing pair is retained.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonCage.Runtime Universal.Flip.Fan

variable {n : ℕ}

def viewsM (n : ℕ) : Meter (List (View (Fin n))) :=
  (tipIndicesM n).next fun xs =>
    concatMap xs fun a => concatMap xs fun b => emit xs fun c => unitOp ⟨a,b,c⟩

def targetsM (n : ℕ) : Meter (List (Fin n × Fin n)) :=
  (tipIndicesM n).next fun xs =>
    (concatMap xs fun i => emit xs fun j => unitOp (i,j)).next fun pairs =>
      select pairs fun ij => unitOp (decide (ij.1 < ij.2))

def viewsCost (n : ℕ) := 4*n^3 + 2*n^2 + 3*n + 3
def targetsCost (n : ℕ) := 5*n^2 + 3*n + 5

theorem viewsM_full (v : View (Fin n)) : v ∈ (viewsM n).out := by
  obtain ⟨a,b,c⟩ := v
  simp [viewsM,Meter.next,tipIndicesM_out,concatMap,emit,unitOp]

theorem targetsM_mem (i j : Fin n) : (i,j) ∈ (targetsM n).out ↔ i < j := by
  simp [targetsM,Meter.next,tipIndicesM_out,concatMap,emit,select,unitOp]

theorem viewsM_length (n : ℕ) : (viewsM n).out.length ≤ n^3 := by
  simp only [viewsM,Meter.next,tipIndicesM_out,concatMap,emit,unitOp,List.length_flatMap,
    List.length_map,List.length_finRange,List.map_const',List.sum_replicate,smul_eq_mul]
  exact le_of_eq (by ring)

theorem targetsM_length (n : ℕ) : (targetsM n).out.length ≤ n^2 := by
  simp only [targetsM,Meter.next,tipIndicesM_out,concatMap,emit,select,unitOp]
  refine (List.length_filter_le _ _).trans ?_
  simp [List.length_flatMap,List.map_const',sq]

theorem viewsM_steps (n : ℕ) : (viewsM n).steps ≤ viewsCost n := by
  simp only [viewsM,viewsCost,Meter.next,tipIndicesM_out,tipIndicesM_steps,concatMap,emit,
    unitOp,List.length_flatMap,List.length_map,List.length_finRange,List.map_const',
    List.sum_replicate,smul_eq_mul,cells_const,loop]
  exact le_of_eq (by ring)

theorem targetsM_steps (n : ℕ) : (targetsM n).steps ≤ targetsCost n := by
  simp only [targetsM,targetsCost,Meter.next,tipIndicesM_out,tipIndicesM_steps,concatMap,emit,
    select,unitOp,List.length_flatMap,List.length_map,List.length_finRange,List.map_const',
    List.sum_replicate,smul_eq_mul,cells_const,loop]
  exact le_of_eq (by ring)

assert_kernel_only viewsM_full
assert_kernel_only targetsM_mem
assert_kernel_only viewsM_length
assert_kernel_only targetsM_length
assert_kernel_only viewsM_steps
assert_kernel_only targetsM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
