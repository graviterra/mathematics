import TetraStereo.Combinatorics.LiftZAtoms

/-! An affine coordinate is determined by its values on the four
face centers. The finite check retains just twenty-two possible anchor rows. -/
namespace Zakharov.Family.LiftZ.Eight
open Ten Face

def small (v : Hist) (q : Q) : Bool :=
  !(q.1 == q.2.1 && q.1 == q.2.2.1 && q.1 == q.2.2.2) &&
  v.all (fun p => p.1 == 0 || decide (0 ≤ dot p.2 q ∧ dot p.2 q ≤ 3))

def rows : List Q := [
  (0,1,1,1),(1,0,1,1),(1,1,0,1),(1,1,1,0),(1,1,1,2),(1,1,2,1),
  (1,1,2,2),(1,2,1,1),(1,2,1,2),(1,2,2,1),(1,2,2,2),(2,1,1,1),
  (2,1,1,2),(2,1,2,1),(2,1,2,2),(2,2,1,1),(2,2,1,2),(2,2,2,1),
  (2,2,2,3),(2,2,3,2),(2,3,2,2),(3,2,2,2)]

set_option maxHeartbeats 3500000 in
theorem validRows {v : Hist} (hv : v ∈ outcomes) (a b c d : Fin 4) :
    let q : Q := (a.val,b.val,c.val,d.val)
    small v q → q ∈ rows := by
  have test : (outcomes.all fun v => decide (∀ a b c d : Fin 4,
      let q : Q := (a.val,b.val,c.val,d.val)
      small v q → q ∈ rows)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test _ hv) a b c d

def bucket (v : Hist) (r s : Q) (x y : ℤ) :=
  (v.map fun p => if dot p.2 r = x ∧ dot p.2 s = y then p.1 else 0).sum

def chart (v : Hist) (r s : Q) : Facet :=
  let f := bucket v r s
  ⟨f 3 0,f 2 1,f 1 2,f 0 3,f 2 0,f 1 1,f 0 2,f 1 0,f 0 1,f 0 0⟩

def codes : List ℕ := [5810900, 9716280, 7403780, 5826280, 7686280, 1310480, 544980, 5045260, 4450360, 935360, 4732860, 544840, 5670052, 5825632, 857232, 1012812, 952812, 187172, 4107572, 4390072, 577572, 499468, 655048, 499424]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem checked : codes.all (fun k => inputs.flatten.contains k) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem projected {v : Hist} (hv : v ∈ outcomes) {r s t : Q}
    (hr : r ∈ rows) (hs : s ∈ rows) (ht : t ∈ rows) (e : adds r s t)
    (b : (chart v r s).Bounded) : (chart v r s).Listed := by
  have test : (rows.all fun r => rows.all fun s => rows.all fun t =>
      !adds r s t || outcomes.all (fun v => codes.contains (chart v r s).code)) = true := by
    decide +kernel
  have step := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test r hr) s hs) t ht
  simp only [e,Bool.not_true,Bool.false_or] at step
  have mem := List.contains_iff_mem.mp (List.all_eq_true.mp step _ hv)
  exact ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp checked _ mem),Facet.decode b⟩

assert_kernel_only validRows
assert_kernel_only projected
end Zakharov.Family.LiftZ.Eight
