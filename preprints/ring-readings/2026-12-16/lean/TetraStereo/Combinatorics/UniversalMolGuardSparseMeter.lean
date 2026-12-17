import TetraStereo.Combinatorics.UniversalMolGuardSparse
import TetraStereo.Combinatorics.UniversalMolGuardMeter

/-! # Exact cost of compiling maximal segment tests

The scan for a site forms its incident-edge list once, then traverses
that list for each bond. Summing over all sites costs exactly two
incidences per edge, so the nested loop is quadratic in the edge count.
No valence bound is used. Costs follow HexagonCage.Runtime.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolGuard
open TetraStereo.OneCenter HexagonCage.Runtime MolQuery
open private collect_steps pair_length from TetraStereo.Combinatorics.UniversalMolGuardMeter

variable (m : RawMolecule)

def sparseLineM (es : List (Edge m)) (c : Fin m.atomCount) : Meter (Rows m) :=
  (select es (fun f => unitOp (decide (f.1 = c ∨ f.2 = c)))).next fun adj =>
    (select es fun e =>
      (unitOp (decide (e.1 ≠ c ∧ e.2 ≠ c))).and
        (forAll adj fun f => unitOp
          (decide (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2)))).next fun kept =>
      emit kept fun e => unitOp (.disjoint e.1 e.2 c c)

def sparseSitesM (ids : List (Fin m.atomCount)) (es : List (Edge m)) :=
  concatMap ids (sparseLineM m es)

def sparseRowsM : Meter (Rows m) :=
  (MolMeter.indicesM m).next fun ids => (edgesM m ids).next fun es =>
    HexagonCage.Runtime.append (sparseSitesM m ids es) (pairRowsM m es)

theorem sparseRowsM_out : (sparseRowsM m).out = sparseRows m := rfl

private theorem sparse_length :
    (sparseSites m (edges m)).length ≤ (edges m).length * m.atomCount := by
  rw [Nat.mul_comm]
  unfold sparseSites
  apply concat_length List.length_finRange.le
  intro c
  rw [List.length_map]
  apply List.length_filter_le

theorem sparseRows_length :
    (sparseRows m).length ≤ (edges m).length * (m.atomCount + (edges m).length) := by
  simp only [sparseRows,List.length_append,Nat.mul_add]
  exact Nat.add_le_add (sparse_length m) (pair_length m)

theorem incident_sum :
    ((List.finRange m.atomCount).map fun c => (incidentEdges m (edges m) c).length).sum =
      2 * (edges m).length := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have all (es : List (Edge m)) (ord : ∀ e ∈ es, e.1 < e.2) :
      ∑ c : Fin m.atomCount, (incidentEdges m es c).length = 2 * es.length := by
    induction es with
    | nil => simp [incidentEdges]
    | cons e es ih =>
      have ne := (ord e (List.mem_cons_self ..)).ne
      have one (c : Fin m.atomCount) :
          (incidentEdges m (e::es) c).length =
            (incidentEdges m es c).length + ((if e.1 = c then 1 else 0) +
              (if e.2 = c then 1 else 0)) := by
        by_cases h : e.1 = c
        · subst c
          simp [incidentEdges,ne.symm]
        by_cases g : e.2 = c <;> simp [incidentEdges,h,g]
      simp only [one,Finset.sum_add_distrib,ih (fun x hx => ord x (List.mem_cons_of_mem _ hx))]
      simp [List.length_cons,Nat.mul_add]
  exact all (edges m) (fun e he => ((mem_edges m e.1 e.2).mp he).1)

private theorem line_steps (es : List (Edge m)) (c : Fin m.atomCount) :
    (sparseLineM m es c).steps + (sparseLineM m es c).out.length =
      loop es.length 1 + (loop es.length 3 + 2) + 1 +
      (incidentEdges m es c).length * (2*es.length) + (sparseLineM m es c).out.length * 3 := by
  simp only [sparseLineM,Meter.next,select,unitOp,Meter.and,Meter.both,forAll,emit,
    cells_const,List.length_map,incidentEdges,loop]
  ring

private theorem linear₂ {A : Type} (xs : List A) (a b d : ℕ) (f g : A → ℕ) :
    cells xs (fun x => a + f x * b + g x * d) =
      loop xs.length a + (xs.map f).sum * b + (xs.map g).sum * d := by
  unfold cells loop
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [← add_assoc,add_comm 1 (a + f i * b + g i * d + 1),
      add_assoc (a + f i * b + g i * d + 1),ih]
    ring

def sparseSiteCost (n h s : ℕ) :=
  loop n (loop h 1 + (loop h 3 + 2) + 1) + 2*h * (2*h) + s * 3

theorem sparseSitesM_exact :
    (sparseSitesM m (List.finRange _) (edges m)).steps =
      sparseSiteCost m.atomCount (edges m).length (sparseSites m (edges m)).length := by
  simp only [sparseSitesM,concatMap,line_steps,linear₂,List.length_finRange,incident_sum,
    sparseSiteCost,sparseSites,List.length_flatMap]
  rfl

def sparseOutputCost (n e h s t : ℕ) :=
  loop n 1 + loop n 1 +
    (loop n (loop n (loop e 1 + loop e 1 + 1 + 1) + 2) + h * 3 +
      (sparseSiteCost n h s + (loop h (loop h 1 + 2) + t * 3) + s + 1) + 1) + 1

def sparseRowsCost (n e h : ℕ) := sparseOutputCost n e h (h*n) (h*h)

theorem sparseRowsM_exact :
    (sparseRowsM m).steps = sparseOutputCost m.atomCount m.bonds.length (edges m).length
      (sparseSites m (edges m)).length (pairRows m (edges m)).length := by
  simp only [sparseRowsM,Meter.next,HexagonCage.Runtime.append,MolMeter.indicesM,cells_const]
  have eo : (edgesM m (List.finRange _)).out = edges m := rfl
  rw [eo,sparseSitesM_exact]
  unfold edgesM pairRowsM
  rw [collect_steps _ _ _ _ (loop m.bonds.length 1 + loop m.bonds.length 1 + 1 + 1)
        (by intro a b; simp only [MolMeter.orderM,MolMeter.directedM,Meter.localOp,
          Meter.both,cells_const]),
      collect_steps _ _ _ _ 1 (by intros; rfl),List.length_finRange]
  rfl

theorem sparseRowsM_steps :
    (sparseRowsM m).steps ≤ sparseRowsCost m.atomCount m.bonds.length (edges m).length := by
  rw [sparseRowsM_exact,sparseRowsCost]
  unfold sparseOutputCost sparseSiteCost
  have := sparse_length m
  have := pair_length m
  gcongr

assert_kernel_only sparseRowsM_out
assert_kernel_only sparseRows_length
assert_kernel_only incident_sum
assert_kernel_only sparseSitesM_exact
assert_kernel_only sparseRowsM_exact
assert_kernel_only sparseRowsM_steps

end TetraStereo.Combinatorics.UniversalStereo.MolGuard
