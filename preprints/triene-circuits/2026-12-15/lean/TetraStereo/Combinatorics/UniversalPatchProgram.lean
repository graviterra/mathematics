import TetraStereo.Combinatorics.UniversalPatchSolve
import TetraStereo.Combinatorics.UniversalPatchReading

/-! # Exact output and worst-case arithmetic cost from finite readings -/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip HexagonCage.Runtime

def Fits (xs : List Reading) (m : V) :=
  ‖m‖^2 = 1 ∧ ∀ x ∈ xs, x.Holds m

def ready (xs : List Reading) : Meter (Bool × List Row) :=
  (forAll xs fun x => unitOp x.ok).both
    (concatMap xs fun x => unitOp x.rows) Prod.mk

def run (xs : List Reading) : Meter (Option Root) :=
  (ready xs).next fun p => (solve p.2).localOp fun z => if p.1 then z else none

def cost (n : ℕ) : ℕ :=
  (loop n 1 + loop n (1+6) + 1) + (charge (n*6) + 1) + 1

theorem count_rows (xs : List Reading) : (xs.flatMap Reading.rows).length = xs.length * 6 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,rows_length,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem run_spec (xs : List Reading) :
    (run xs).out = (if xs.all Reading.ok then (solve (xs.flatMap Reading.rows)).out else none) ∧
    (run xs).steps = cost xs.length := by
  simp only [run,ready,Meter.next,Meter.localOp,Meter.both,forAll,concatMap,unitOp,
    rows_length,cells_const,(solve_spec _).2,count_rows,cost]
  exact ⟨trivial,trivial⟩

theorem fits_iff (xs : List Reading) (m : V) :
    Fits xs m ↔ xs.all Reading.ok = true ∧ Feasible ((xs.flatMap Reading.rows).map Row.face) m := by
  simp only [Fits,← rows_iff,Feasible,Pass,List.forall_mem_map,List.forall_mem_flatMap,
    List.all_eq_true]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun x h => (b x h).1,a,fun x h => (b x h).2.2⟩
  rintro ⟨g,a,b⟩
  exact ⟨a,fun x h => ⟨g x h,a,b x h⟩⟩

theorem valid_rows (xs : List Reading) (h : xs.all Reading.ok = true) :
    Valid (xs.flatMap Reading.rows) := by
  intro r hr
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp hr
  exact rows_valid x (List.all_eq_true.mp h x hx) r m

theorem returns (xs : List Reading) (z : Root) (e : (run xs).out = some z) :
    Fits xs z.point ∧ Well z ∧
      ∀ i, IsIntegral ℚ (z.point i) ∧ (minpoly ℚ (z.point i)).natDegree ≤ 8 := by
  rw [(run_spec xs).1] at e
  split at e
  · rename_i h
    obtain ⟨w,f⟩ := sound _ (valid_rows xs h) z e
    exact ⟨(fits_iff xs _).mpr ⟨h,f⟩,w,degree z w.1 w.2.1 w.2.2⟩
  contradiction

theorem rejects (xs : List Reading) :
    (run xs).out = none ↔ ¬∃ m, Fits xs m := by
  rw [(run_spec xs).1]
  simp only [fits_iff]
  split
  · rename_i h
    simp only [h,true_and,none_iff _ (valid_rows xs h)]
  · rename_i h
    simp [h]

theorem cubic (n : ℕ) : cost n = 864*n^3 + 828*n^2 + 172*n + 28 := by
  unfold cost charge count loop
  ring

assert_kernel_only count_rows
assert_kernel_only run_spec
assert_kernel_only fits_iff
assert_kernel_only returns
assert_kernel_only rejects
assert_kernel_only cubic
end TetraStereo.Combinatorics.Universal.Patch
