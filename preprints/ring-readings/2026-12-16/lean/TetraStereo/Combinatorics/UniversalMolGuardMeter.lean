import TetraStereo.Combinatorics.UniversalMolGuard
import TetraStereo.Combinatorics.UniversalMolMeterBuild

/-! # Eager arithmetic RAM accounting for embedding guards

The index vector is built once. Discovery checks each ordered index pair
with a full two-way bond-order scan. Subsequent scans use the resulting
undirected edge list. The exact cost charges only retained output cells
for construction and concatenation, and the upper bound uses vector lengths.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolGuard
open TetraStereo.OneCenter HexagonCage.Runtime MolQuery
open private linear from TetraStereo.Combinatorics.UniversalMolMeterPairs

private def collect {A B C : Type} (xs : List A) (ys : List B)
    (test : A → B → Meter Bool) (make : A → B → C) : Meter (List C) :=
  concatMap xs fun x => (select ys (test x)).next fun bs =>
    emit bs fun y => unitOp (make x y)

private theorem collect_steps {A B C : Type} (xs : List A) (ys : List B)
    (test : A → B → Meter Bool) (make : A → B → C) (k : ℕ)
    (cost : ∀ a b, (test a b).steps = k) :
    (collect xs ys test make).steps =
      loop xs.length (loop ys.length k + 2) + (collect xs ys test make).out.length * 3 := by
  let kept (x : A) := ys.filter fun y => (test x y).out
  have one (x : A) :
      ((select ys (test x)).next fun bs => emit bs fun y => unitOp (make x y)).steps +
      ((select ys (test x)).next fun bs => emit bs fun y => unitOp (make x y)).out.length =
        loop ys.length k + 2 + (kept x).length * 3 := by
    simp only [Meter.next,select,emit,unitOp,cost,cells_const,List.length_map,loop,kept]
    ring
  simp only [collect,concatMap,one,linear,List.length_flatMap]
  simp only [Meter.next,select,emit,List.length_map,kept]

private theorem collect_length {A B C : Type} (xs : List A) (ys : List B)
    (test : A → B → Meter Bool) (make : A → B → C) :
    (collect xs ys test make).out.length ≤ xs.length * ys.length := by
  apply concat_length le_rfl
  intro x
  simp only [Meter.next,select,emit,List.length_map]
  apply List.length_filter_le

variable (m : RawMolecule)

def edgesM (ids : List (Fin m.atomCount)) : Meter (List (Edge m)) :=
  collect ids ids
    (fun a b => (MolMeter.orderM m a b).localOp fun o => decide (a < b ∧ 0 < o))
    Prod.mk

def siteRowsM (ids : List (Fin m.atomCount)) (es : List (Edge m)) : Meter (Rows m) :=
  collect es ids (fun e c => unitOp (decide (e.1 ≠ c ∧ e.2 ≠ c)))
    fun e c => .disjoint e.1 e.2 c c

def pairRowsM (es : List (Edge m)) : Meter (Rows m) :=
  collect es es (fun e f =>
    unitOp (decide (e.1 < f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)))
    fun e f => .disjoint e.1 e.2 f.1 f.2

def rowsM : Meter (Rows m) :=
  (MolMeter.indicesM m).next fun ids => (edgesM m ids).next fun es =>
    HexagonCage.Runtime.append (siteRowsM m ids es) (pairRowsM m es)

theorem rowsM_out : (rowsM m).out = rows m := rfl

private theorem site_length : (siteRows m (edges m)).length ≤ (edges m).length * m.atomCount := by
  change (siteRowsM m (List.finRange _) (edges m)).out.length ≤ _
  unfold siteRowsM
  exact (collect_length _ _ _ _).trans (by rw [List.length_finRange])

private theorem pair_length :
    (pairRows m (edges m)).length ≤ (edges m).length * (edges m).length := by
  change (pairRowsM m (edges m)).out.length ≤ _
  unfold pairRowsM
  exact collect_length _ _ _ _

theorem rows_length :
    (rows m).length ≤ (edges m).length * (m.atomCount + (edges m).length) := by
  simp only [rows,List.length_append,Nat.mul_add]
  exact Nat.add_le_add (site_length m) (pair_length m)

def outputCost (n e h s t : ℕ) :=
  loop n 1 + loop n 1 +
    (loop n (loop n (loop e 1 + loop e 1 + 1 + 1) + 2) + h * 3 +
      (loop h (loop n 1 + 2) + s * 3 +
      (loop h (loop h 1 + 2) + t * 3) + s + 1) + 1) + 1

def rowsCost (n e h : ℕ) := outputCost n e h (h*n) (h*h)

theorem rowsM_exact :
    (rowsM m).steps = outputCost m.atomCount m.bonds.length (edges m).length
      (siteRows m (edges m)).length (pairRows m (edges m)).length := by
  simp only [rowsM,Meter.next,HexagonCage.Runtime.append,MolMeter.indicesM,cells_const]
  have eo : (edgesM m (List.finRange _)).out = edges m := rfl
  rw [eo]
  unfold edgesM siteRowsM pairRowsM
  rw [collect_steps _ _ _ _ (loop m.bonds.length 1 + loop m.bonds.length 1 + 1 + 1)
        (by intro a b; simp only [MolMeter.orderM,MolMeter.directedM,Meter.localOp,
          Meter.both,cells_const]),
      collect_steps _ _ _ _ 1 (by intros; rfl),
      collect_steps _ _ _ _ 1 (by intros; rfl),
      List.length_finRange]
  rfl

theorem rowsM_steps :
    (rowsM m).steps ≤ rowsCost m.atomCount m.bonds.length (edges m).length := by
  rw [rowsM_exact,rowsCost]
  unfold outputCost
  have := site_length m
  have := pair_length m
  gcongr

assert_kernel_only rowsM_out
assert_kernel_only rows_length
assert_kernel_only rowsM_exact
assert_kernel_only rowsM_steps

end TetraStereo.Combinatorics.UniversalStereo.MolGuard
