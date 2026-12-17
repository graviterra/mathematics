import TetraStereo.Combinatorics.UniversalMolDistanceLocalGram
import TetraStereo.Combinatorics.UniversalAtlasSegment

/-! # Reflection-invariant stereochemical tests on symbolic squared distances

All expressions use only the supplied distance polynomials. No variables for
a spatial frame, segment parameters, lengths or cosines are introduced.
Gram columns preserve segment contact even for parallel or zero directions.
The hand clause is deliberately vacuous here. Signed volumes require a
common orientation choice, which is addressed outside this local test.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic
open HexagonStrip Universal
open scoped InnerProductSpace

variable {I α : Type}

def localHolds (p : I → V) : Constraint I → Prop
  | .hand .. => True
  | c => c.Holds p

variable (D : I → I → Expr α)

/-- Gram column of direction i with two segment directions and their offset. -/
def gramColumn (a b c d : I) (i : Fin 3) : Vec α :=
  let edges := ![(b,a),(d,c),(c,a)]
  fun j => polarExpr D (edges j) (edges i)

def disjointTest (a b c d : I) : Formula α :=
  let col := gramColumn D a b c d
  .not (contactTest (col 0) (col 1) (col 2))

def cosineTest (i x j : I) (b : Band) : Formula α :=
  let d := D i x * D j x
  let t := polarExpr D (i,x) (j,x)
  .and (.lt 0 d) (.or
    (.and (.le 0 t) (b.signed.test (t*t) d))
    (.and (.lt t 0) (b.signed.test (-(t*t)) d)))

def localTest : Constraint I → Formula α
  | .bond i j b | .nonbond i j b => b.signed.test (D i j) 1
  | .dot i x j b => b.test (polarExpr D (i,x) (j,x)) 1
  | .bend i x j b => cosineTest D i x j b
  | .hand .. => .top
  | .alkene l a b r g => planarTest D l a b r g
  | .disjoint a b c d => disjointTest D a b c d

section
variable {D} {ρ : α → ℝ} {p : I → V}
  (h : ∀ i j, (D i j).eval ρ = ‖p i - p j‖^2)
include h

theorem realize_column (a b c d : I) (i : Fin 3) :
    Vec.realize ρ (gramColumn D a b c d i) =
      Atlas.Segment.column (p b-p a) (p d-p c) (p c-p a)
        (p (![b,d,c] i) - p (![a,c,a] i)) := by
  ext j
  let edges := ![(b,a),(d,c),(c,a)]
  change (polarExpr D (edges j) (edges i)).eval ρ = _
  rw [eval_polar h]
  fin_cases j <;> fin_cases i <;> rfl

theorem disjointTest_iff (a b c d : I) :
    (disjointTest D a b c d).Holds ρ ↔ Separated (p a) (p b) (p c) (p d) := by
  rw [disjointTest,Formula.Holds,contactTest_iff,
    realize_column h,realize_column h,realize_column h,separated_iff]
  exact not_congr (Atlas.Segment.column_meets _ _ _)

theorem cosineTest_iff (i x j : I) (b : Band) :
    (cosineTest D i x j b).Holds ρ ↔ Bend b (p i-p x) (p j-p x) := by
  let d := D i x * D j x
  let m := ‖p i-p x‖ * ‖p j-p x‖
  have hd : d.eval ρ = m^2 := by simp [d,m,h,mul_pow]
  have hm : 0 ≤ m := by unfold m; positivity
  have hp : 0 < d.eval ρ ↔ 0 < m := by
    rw [hd]
    exact ⟨fun gt => lt_of_le_of_ne hm (fun e => (sq_pos_iff.mp gt) e.symm),sq_pos_of_pos⟩
  simp only [cosineTest,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero,Bend]
  rw [hp]
  apply and_congr_right
  intro pos
  have hd' := hp.mpr pos
  rw [Band.test_iff _ _ _ _ hd',Band.test_iff _ _ _ _ hd',
    ← Band.signed_iff b,abs_div,abs_of_pos pos,div_mul_div_comm]
  rw [Expr.eval_neg,Expr.eval_mul,eval_polar h,hd,pow_two]
  rcases lt_or_ge ⟪p i-p x,p j-p x⟫_ℝ 0 with ht|ht
  · simp [m,abs_of_neg ht,ht,not_le.mpr ht]
  · simp [m,abs_of_nonneg ht,ht,not_lt.mpr ht]

private theorem length_iff (i j : I) (b : Band) :
    (b.signed.test (D i j) 1).Holds ρ ↔ b.contains ‖p i-p j‖ := by
  rw [Band.test_iff _ _ _ _ (by simp),h,← Band.signed_iff b]
  simp [sq]

end

theorem local_iff (D : I → I → Expr α) (ρ : α → ℝ) (p : I → V)
    (h : ∀ i j, (D i j).eval ρ = ‖p i - p j‖^2) (c : Constraint I) :
    (localTest D c).Holds ρ ↔ localHolds p c := by
  cases c with
  | bond i j b | nonbond i j b => exact length_iff h i j b
  | dot i x j b =>
    rw [localTest,Band.test_iff _ _ _ _ (by simp),eval_polar h]
    simp [localHolds,Constraint.Holds]
  | bend i x j b => exact cosineTest_iff h i x j b
  | hand => rfl
  | alkene l a b r g => exact planarTest_iff h l a b r g
  | disjoint a b c d => exact disjointTest_iff h a b c d

assert_kernel_only realize_column
assert_kernel_only disjointTest_iff
assert_kernel_only cosineTest_iff
assert_kernel_only local_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic
