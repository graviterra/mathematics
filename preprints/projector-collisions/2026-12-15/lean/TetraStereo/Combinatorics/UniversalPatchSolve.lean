import TetraStereo.Combinatorics.UniversalPatchCheck
import TetraStereo.Combinatorics.UniversalPatchDegree

/-! # A witness-producing algorithm with an explicit cubic schedule

The schedule charges a fixed-dimensional arithmetic expression as one
local operation. Each test of one original row includes one comparison
of nested radicals by rational signs. Loop charges are for a full pass,
even when the first match is early. They include pair and sign expansion.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonCage.Runtime

def pairM (L : List Row) : Meter (List (Row × Row)) :=
  (concatMap L fun r =>
    (unitOp (side r :: L)).next fun rest => emit rest fun t => unitOp (r,t)).localOp
      (fun ps => (eX,eY)::ps)

def trialM (L : List Row) : Meter (List Trial) :=
  (pairM L).next fun ps => concatMap ps fun p => unitOp [(p,1),(p,-1)]

def solve (L : List Row) : Meter (Option Root) :=
  ((trialM L).next fun xs => first xs (inspect L)).localOp (Option.map trial)

def count (n : ℕ) := 1 + n * (n+1)

def charge (n : ℕ) :=
  let p := count n
  let groups := loop n (1 + loop (n+1) 1 + 1 + (n+1)) + 1
  let schedule := groups + loop p (1+2) + 1
  schedule + loop (p*2) (1 + (1 + loop n 1 + 1) + 1) + 1 + 1

theorem inspect_steps (L : List Row) (x : Trial) :
    (inspect L x).steps = 1 + (1 + loop L.length 1 + 1) + 1 := by
  simp only [inspect,Meter.next,unitOp,Meter.and,Meter.both,forAll,cells_const]

theorem schedule (L : List Row) :
    (trialM L).out = trials L ∧
    (trialM L).steps = (loop L.length (1 + loop (L.length+1) 1 + 1 + (L.length+1)) + 1)
      + loop (count L.length) (1+2) + 1 := by
  have h : (pairM L).out = pairs L := rfl
  have c : (pairM L).steps = loop L.length (1 + loop (L.length+1) 1 + 1 + (L.length+1)) + 1 := by
    simp only [pairM,concatMap,Meter.localOp,Meter.next,emit,unitOp,cells_const,
      List.length_map,List.length_cons]
  simp only [trialM,Meter.next,concatMap,unitOp,c,h,List.length_cons,List.length_nil,
    cells_const,size,count,trials]
  exact ⟨rfl,trivial⟩

theorem solve_spec (L : List Row) :
    (solve L).out = ((trials L).find? fun x => (inspect L x).out).map trial ∧
    (solve L).steps = charge L.length := by
  obtain ⟨out,c⟩ := schedule L
  have c2 : (trials L).length = count L.length * 2 := by
    exact (List.length_product (pairs L) ([1,-1] : List ℚ)).trans (by rw [size]; rfl)
  have c3 : (fun x => (inspect L x).steps) = (fun _ => 1 + (1 + loop L.length 1 + 1) + 1) :=
    funext (inspect_steps L)
  simp only [solve,Meter.localOp,Meter.next,first,out,c,c3,cells_const,c2,charge]
  exact ⟨trivial,trivial⟩

theorem sound (L : List Row) (ok : Valid L) (z : Root) (e : (solve L).out = some z) :
    Well z ∧ Feasible (L.map Row.face) z.point := by
  rw [(solve_spec L).1] at e
  obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp e
  have g := List.find?_some h
  exact ((inspect_iff L ok x (List.mem_of_find?_eq_some h)).mp g).2

theorem none_iff (L : List Row) (ok : Valid L) :
    (solve L).out = none ↔ ¬∃ m, Feasible (L.map Row.face) m := by
  constructor
  · intro e f
    obtain ⟨x,h,g⟩ := hit L ok f
    rw [(solve_spec L).1,Option.map_eq_none_iff] at e
    exact List.find?_eq_none.mp e x h g
  intro f
  cases h : (solve L).out with
  | none => rfl
  | some z => exact (f ⟨_,(sound L ok z h).2⟩).elim

theorem bounded_degree (L : List Row) (ok : Valid L)
    (yes : ∃ m, Feasible (L.map Row.face) m) :
    ∃ z, (solve L).out = some z ∧ Feasible (L.map Row.face) z.point ∧
      ∀ i, IsIntegral ℚ (z.point i) ∧ (minpoly ℚ (z.point i)).natDegree ≤ 8 := by
  cases h : (solve L).out with
  | none => exact ((none_iff L ok).mp h yes).elim
  | some z =>
    obtain ⟨⟨a,b,e⟩,k⟩ := sound L ok z h
    exact ⟨z,rfl,k,degree z a b e⟩

assert_kernel_only schedule
assert_kernel_only solve_spec
assert_kernel_only sound
assert_kernel_only none_iff
assert_kernel_only bounded_degree
end TetraStereo.Combinatorics.Universal.Patch
