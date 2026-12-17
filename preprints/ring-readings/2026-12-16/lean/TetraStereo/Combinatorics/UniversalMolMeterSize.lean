import TetraStereo.Combinatorics.UniversalMolMeter

/-! # An input-size bound for graph checking with all seven spatial templates -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMeter
open OneCenter HexagonCage.Runtime MolQuery Universal.Work Universal UniversalCarbon

variable {I α : Type}

private theorem band_size (b : Band) (n d : Expr α) :
    formulaNodes (b.test n d) ≤ 2*(exprNodes n + exprNodes d + 3)+1 := by
  obtain ⟨l,u,p,q⟩ := b
  have e (a : ℚ) : exprNodes (.rat a * d) = 1 + exprNodes d + 1 := rfl
  cases l <;> cases u <;> cases p <;> cases q <;>
    simp only [Band.test,formulaNodes,e,if_true,Bool.false_eq_true,if_false] <;> omega

private theorem any3 {f : Fin 3 → Formula α} {k : ℕ} (h : ∀ i, formulaNodes (f i) = k) :
    formulaNodes (Formula.any (List.finRange 3) f) = 1+3*(k+1) := by
  change formulaNodes (f 0) + (formulaNodes (f 1) + (formulaNodes (f 2) + 1 + 1) + 1) + 1 = _
  rw [h,h,h]
  omega

private theorem times (x y : Expr α) :
    exprNodes (x*y) = exprNodes x + exprNodes y + 1 := rfl
private theorem adds (x y : Expr α) :
    exprNodes (x+y) = exprNodes x + exprNodes y + 1 := rfl
private theorem veq (u v : Vec α) :
    formulaNodes (vecEq u v) =
      exprNodes (u 0) + exprNodes (v 0) + 1 +
      (exprNodes (u 1) + exprNodes (v 1) + 1 +
      (exprNodes (u 2) + exprNodes (v 2) + 1 + 1 + 1) + 1) + 1 := rfl

set_option maxHeartbeats 380000 in
theorem segment (a b c d : I) :
    formulaNodes ((Constraint.disjoint a b c d).compile position) = 3788 := by
  let u := minus (position b) (position a)
  let v := minus (position d) (position c)
  let w := minus (position c) (position a)
  have p : formulaNodes (onPartTest u w) = 295 := by
    simp only [onPartTest,formulaNodes,veq,sqExpr,innerExpr,scale,
      minus,position,u,w,times,exprNodes]
  have q : formulaNodes (onPartTest u (plus w v)) = 391 := by
    simp only [onPartTest,formulaNodes,veq,sqExpr,innerExpr,scale,plus,
      minus,position,u,v,w,times,exprNodes]
  have r : formulaNodes (onPartTest v (scale (-1) w)) = 391 := by
    simp only [onPartTest,formulaNodes,veq,sqExpr,innerExpr,scale,
      minus,position,v,w,times,exprNodes]
  have s (i j : Fin 3) : formulaNodes (cramerExpr u v w i j) = 299 := by
    simp only [cramerExpr,formulaNodes,veq,minorExpr,scale,plus,
      minus,position,u,v,w,times,adds,exprNodes]
  have t := any3 (f := fun i => Formula.any (List.finRange 3) (cramerExpr u v w i))
    (fun i => any3 (s i))
  change formulaNodes (Formula.not (contactTest u v w)) = _
  simp only [contactTest,formulaNodes,p,q,r,t]


/-- Every legal distance, bend, handedness, alkene and disjointness
test has a fixed straight-line upper bound, including all scalar terms. -/
theorem local_size (c : Constraint I) : formulaNodes (c.compile position) ≤ 3788 := by
  cases c with
  | bond i j b | nonbond i j b =>
    apply (band_size b.signed (sqExpr (minus (position i) (position j))) 1).trans
    change 2 * (23 + 1 + 3) + 1 ≤ 3788
    decide
  | dot i x j b =>
    apply (band_size b (innerExpr (minus (position i) (position x))
      (minus (position j) (position x))) 1).trans
    change 2 * (23 + 1 + 3) + 1 ≤ 3788
    decide
  | bend i x j b =>
    let t := innerExpr (minus (position i) (position x)) (minus (position j) (position x))
    let d := sqExpr (minus (position i) (position x)) * sqExpr (minus (position j) (position x))
    have p := band_size b.signed (t*t) d
    have q := band_size b.signed (-(t*t)) d
    change formulaNodes (b.signed.test (t*t) d) ≤ 2 * (47+47+3)+1 at p
    change formulaNodes (b.signed.test (-(t*t)) d) ≤ 2 * (49+47+3)+1 at q
    change 49 + (25 + formulaNodes (b.signed.test (t*t) d) + 1 +
      (25 + formulaNodes (b.signed.test (-(t*t)) d) + 1) + 1) + 1 ≤ 3788
    omega
  | hand _ _ _ _ s => cases s <;> change 61 ≤ 3788 <;> decide
  | alkene _ _ _ _ s => cases s <;> change 61 + 97 + 1 ≤ 3788 <;> decide
  | disjoint a b c d => rw [segment]

private theorem every_size (xs : List I) (f : I → Formula α) (b : ℕ)
    (h : ∀ i, formulaNodes (f i) ≤ b) : formulaNodes (Formula.all xs f) ≤ loop xs.length b := by
  induction xs with
  | nil => change 1 ≤ 1 + 0 * (b+1); simp
  | cons x xs ih =>
    change formulaNodes (f x) + formulaNodes (Formula.all xs f) + 1 ≤ _
    rw [List.length_cons,loop,Nat.add_mul,one_mul]
    rw [loop] at ih
    have := h x
    omega

private theorem distinct_size [DecidableEq I] (xs : List I) :
    formulaNodes (distinct xs position) ≤ loop xs.length (loop xs.length 14) := by
  apply every_size
  intro i
  apply le_trans (every_size _ _ 14 (fun _ => le_rfl))
  exact loop_mono (List.length_filter_le _ _) le_rfl

theorem compiled_size [DecidableEq I] (xs : List I) (rows : List (Constraint I)) :
    formulaNodes (compile xs rows) ≤
      15*xs.length^2 + 2*xs.length + 3789*rows.length + 3 := by
  change formulaNodes (distinct xs position) +
    formulaNodes (Formula.all rows (fun c => c.compile position)) + 1 ≤ _
  apply le_trans (Nat.add_le_add_right
    (Nat.add_le_add (distinct_size xs) (every_size _ _ 3788 local_size)) _)
  unfold loop
  exact le_of_eq (by ring)

def checkerCost (n e a k : ℕ) :=
  buildCost n e k + 26*n^2 + 6*n + 3906*(n.choose 2 + n + a) + 9

theorem checker (m : RawMolecule) (law : MolPairs.Law) (k : ℕ) (extra : Rows m)
    (r : Report m) :
    (runM m law k extra (some r)).steps ≤
      checkerCost m.atomCount m.bonds.length extra.length k := by
  cases h : build? m law extra with
  | none =>
    apply (run_steps m law k extra (some r)).trans
    rw [budget,h,finishCost,checkerCost]
    omega
  | some rows =>
    apply (check_bound m law k extra r h).trans
    have a := compiled_size (List.finRange m.atomCount) rows
    rw [List.length_finRange,rows_length m law extra h] at a
    have := count_le m
    unfold checkerCost
    omega

assert_kernel_only segment
assert_kernel_only local_size
assert_kernel_only compiled_size
assert_kernel_only checker

end TetraStereo.Combinatorics.UniversalStereo.MolMeter
