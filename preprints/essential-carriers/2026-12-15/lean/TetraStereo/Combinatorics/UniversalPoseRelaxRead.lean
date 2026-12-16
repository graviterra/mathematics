import TetraStereo.Combinatorics.UniversalPoseQuery

/-! # A shared oriented normal with independent tolerances at each site

Each site supplies its own upper bound on squared axial residual and
lower bound on squared carrier agreement. Carrier positivity, nonzero
axis and nonzero raw normals are compulsory. The comparison may be
strict, so pointwise open tests can be distinguished from uniform slack.
-/
namespace TetraStereo.Combinatorics.Universal.Pose.Relax
open HexagonStrip UniversalStereo UniversalCarbon Twist
open scoped InnerProductSpace

structure Reading (I : Type) where
  probe : Probe I
  axial : ℚ
  margin : ℚ
  strict : Bool := false
  deriving DecidableEq, Repr

variable {I α : Type}

def Accepts (a : V) (r : Fin 4 → V) (m : V) (u t : ℝ) (strict : Bool) : Prop :=
  a ≠ 0 ∧ ‖m‖^2 = 1 ∧ ⟪a,m⟫_ℝ^2 ≤ u * ‖a‖^2 ∧ ∀ i,
    0 < ⟪m,r i⟫_ℝ ∧
    (if strict then t * ‖r i‖^2 < ⟪m,r i⟫_ℝ^2 else t * ‖r i‖^2 ≤ ⟪m,r i⟫_ℝ^2)

theorem zero_iff (a : V) (r : Fin 4 → V) (m : V) (t : ℝ) :
    Accepts a r m 0 t false ↔ Fits a r t m := by
  have e : ⟪a,m⟫_ℝ^2 ≤ 0 ↔ ⟪a,m⟫_ℝ = 0 := by
    rw [← sq_eq_zero_iff (a := ⟪a,m⟫_ℝ)]
    exact ⟨fun h => le_antisymm h (sq_nonneg _),le_of_eq⟩
  simp only [Accepts,Fits,zero_mul,e,Bool.false_eq_true,if_false]
  tauto

def checkPlane (a : Vec α) (r : Fin 4 → Vec α) (m : Vec α)
    (u t : ℚ) (strict : Bool) : Formula α :=
  let x := innerExpr a m
  .and (.lt 0 (sqExpr a)) (.and (.eq (sqExpr m) 1)
    (.and (.le (x*x) (Expr.rat u * sqExpr a))
      (.all (List.finRange 4) fun i =>
        let y := innerExpr m (r i)
        let b := Expr.rat t * sqExpr (r i)
        .and (.lt 0 y) (if strict then .lt b (y*y) else .le b (y*y)))))

theorem plane_iff (a : Vec α) (r : Fin 4 → Vec α) (m : Vec α)
    (u t : ℚ) (strict : Bool) (ρ : α → ℝ) :
    (checkPlane a r m u t strict).Holds ρ ↔
    Accepts (Vec.realize ρ a) (fun i => Vec.realize ρ (r i)) (Vec.realize ρ m) u t strict := by
  cases strict <;> simp [checkPlane,Accepts,sq_pos_iff,← sq]

def Reading.Holds (x : Reading I) (p : I → V) (m : V) : Prop :=
  Accepts (p x.probe.site.b - p x.probe.site.a)
    (x.probe.site.normals x.probe.order p) m x.axial x.margin x.strict

abbrev Input (I : Type) := Fin 3 ⊕ Coord I
def atom (i : I) : Vec (Input I) := fun j => .var (.inr (i,j))
def normal : Vec (Input I) := fun j => .var (.inl j)

def Reading.test (x : Reading I) : Formula (Input I) :=
  checkPlane (minus (atom x.probe.site.b) (atom x.probe.site.a))
    (x.probe.site.expressions x.probe.order atom) normal x.axial x.margin x.strict

theorem Reading.test_iff (x : Reading I) (d : Fin 3 → ℝ) (ρ : Coord I → ℝ) :
    x.test.Holds (Sum.elim d ρ) ↔ x.Holds (decode ρ) (WithLp.toLp 2 d) := by
  rw [test,plane_iff,realize_minus,Holds]
  simp only [Site.normal_eval]
  rfl

def group (xs : List (Reading I)) : Formula (Input I) := .all xs Reading.test

theorem group_iff (xs : List (Reading I)) (d : Fin 3 → ℝ) (ρ : Coord I → ℝ) :
    (group xs).Holds (Sum.elim d ρ) ↔
    ∀ x ∈ xs, x.Holds (decode ρ) (WithLp.toLp 2 d) := by
  simp only [group,Formula.holds_all,Reading.test_iff]

assert_kernel_only zero_iff
assert_kernel_only plane_iff
assert_kernel_only Reading.test_iff
assert_kernel_only group_iff
end TetraStereo.Combinatorics.Universal.Pose.Relax
