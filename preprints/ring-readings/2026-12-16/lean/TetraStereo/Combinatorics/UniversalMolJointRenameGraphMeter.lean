import TetraStereo.Combinatorics.UniversalMolJointRenameGraph
import TetraStereo.Combinatorics.UniversalMolJointIndexMeter

/-!
# Cost of generating a relabelling scheme from a colored graph

Assume indexed vertex and edge colors with fixed cost comparison.
Each accepted partial assignment is materialized as an indexed vector.
The next extension thus pays one local test per assigned vertex with
a bounded number of table reads, even at the last level of the search.
The bound allows all n^k functions to reach level k before pruning.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open HexagonCage.Runtime

variable {n : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B]
    (v : Fin n → A) (e : Fin n → Fin n → B)

namespace Search

def acceptsM (a : Fin n) (xs : List (Fin n)) (g : Fin n → Fin n) (y : Fin n) :=
  (unitOp (decide (v y = v a ∧ e y y = e a a))).and
    (forAll xs fun i => unitOp (decide (y ≠ g i ∧ e y (g i) = e a i ∧ e (g i) y = e i a)))

def extendM (a : Fin n) (xs : List (Fin n)) (g : Fin n → Fin n) :=
  (Meter.mk (List.finRange n) (loop n 1)).next fun ys =>
    (select ys (acceptsM v e a xs g)).next fun zs =>
      emit zs fun y => cache fun i => unitOp (Function.update g a y i)

def extendCost (n k : ℕ) :=
  loop n 1 + (loop n (1 + loop k 1 + 1) + loop n (loop n 1) + 1) + 1

theorem extendM_out (a : Fin n) (xs : List (Fin n)) (g : Fin n → Fin n) :
    (extendM v e a xs g).out = extend v e a xs g := by
  simp only [extendM,Meter.next,emit,cache_out,unitOp]
  rfl

theorem extendM_steps (a : Fin n) (xs : List (Fin n)) (g : Fin n → Fin n) :
    (extendM v e a xs g).steps ≤ extendCost n xs.length := by
  have le := List.length_filter_le (accepts v e a xs g) (List.finRange n)
  rw [List.length_finRange] at le
  have fee (y : Fin n) : (cache fun i => unitOp (Function.update g a y i)).steps = loop n 1 :=
    cache_steps _ fun _ => rfl
  have test (y : Fin n) : (acceptsM v e a xs g y).steps = 1 + loop xs.length 1 + 1 := by
    simp only [acceptsM,Meter.and,Meter.both,forAll,unitOp,cells_const]
  simp only [extendM,Meter.next,emit,select,fee,test,cells_const,List.length_finRange,extendCost]
  gcongr
  exact le

theorem extend_length (a : Fin n) (xs : List (Fin n)) (g : Fin n → Fin n) :
    (extend v e a xs g).length ≤ n := by
  simp only [extend,List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem candidates_length (xs : List (Fin n)) :
    (candidates v e xs).length ≤ n ^ xs.length := by
  induction xs with
  | nil => simp [candidates]
  | cons a xs ih =>
    rw [candidates,List.length_cons,pow_succ]
    exact concat_length ih (extend_length v e a xs)

def candidatesM : List (Fin n) → Meter (List (Fin n → Fin n))
  | [] => (cache fun i => unitOp i).localOp fun g => [g]
  | a :: xs => (candidatesM xs).next fun gs => concatMap gs (extendM v e a xs)

def cost (n : ℕ) : ℕ → ℕ
  | 0 => loop n 1 + 1
  | k + 1 => cost n k + loop (n ^ k) (extendCost n k + n) + 1

theorem candidatesM_out (xs : List (Fin n)) :
    (candidatesM v e xs).out = candidates v e xs := by
  induction xs with
  | nil =>
    simp only [candidatesM,Meter.localOp,cache_out,unitOp]
    rfl
  | cons a xs ih =>
    simp only [candidatesM,Meter.next,concatMap,ih,extendM_out,candidates]

theorem candidatesM_steps (xs : List (Fin n)) :
    (candidatesM v e xs).steps ≤ cost n xs.length := by
  induction xs with
  | nil =>
    have base : (cache (n := n) fun i => unitOp i).steps = loop n 1 := cache_steps _ fun _ => rfl
    simp only [candidatesM,Meter.localOp,base,List.length_nil,cost,le_refl]
  | cons a xs ih =>
    simp only [candidatesM,Meter.next,concatMap,candidatesM_out,List.length_cons,cost]
    refine Nat.succ_le_succ (Nat.add_le_add ih (cells_le (candidates_length v e xs) ?_))
    intro g _
    rw [extendM_out]
    exact Nat.add_le_add (extendM_steps v e a xs g) (extend_length v e a xs g)

end Search

def graphM : Meter (Scheme n) :=
  let result := Search.candidatesM v e (List.finRange n)
  have eq : result.out = (graph v e).moves := Search.candidatesM_out v e _
  ⟨{ moves := result.out
     identity := by rw [eq]; exact (graph v e).identity
     comp := by rw [eq]; exact (graph v e).comp
     inverse := by rw [eq]; exact (graph v e).inverse },
   loop n 1 + result.steps + 1⟩

def graphCost (n : ℕ) := loop n 1 + Search.cost n n + 1

theorem graphM_out : (graphM v e).out = graph v e := by
  have ext {s t : Scheme n} (h : s.moves = t.moves) : s = t := by
    cases s
    cases t
    congr
  exact ext (Search.candidatesM_out v e _)

theorem graphM_steps : (graphM v e).steps ≤ graphCost n := by
  have h := Search.candidatesM_steps v e (List.finRange n)
  rw [List.length_finRange] at h
  exact Nat.succ_le_succ (Nat.add_le_add_left h _)

assert_kernel_only Search.extendM_out
assert_kernel_only Search.extendM_steps
assert_kernel_only Search.candidates_length
assert_kernel_only Search.candidatesM_out
assert_kernel_only Search.candidatesM_steps
assert_kernel_only graphM_out
assert_kernel_only graphM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
