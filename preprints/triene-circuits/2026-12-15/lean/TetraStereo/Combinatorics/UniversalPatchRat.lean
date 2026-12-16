import TetraStereo.Combinatorics.UniversalPatchBoundary
import TetraStereo.Combinatorics.UniversalPatchPair
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-! # Rational input rows and candidate coordinates for a spherical patch

The signed height of each plane is a rational coefficient times
the square root of a nonnegative rational. Candidate coordinates
need only a fixed tower of square roots regardless of list length.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip
open scoped InnerProductSpace

abbrev Q := Fin 3 → ℚ
def dot (a b : Q) : ℚ := a 0*b 0 + a 1*b 1 + a 2*b 2
def cross (a b : Q) : Q :=
  ![a 1*b 2 - a 2*b 1,a 2*b 0 - a 0*b 2,a 0*b 1 - a 1*b 0]
noncomputable def lift (a : Q) : V := WithLp.toLp 2 fun i => (a i : ℝ)
structure Row where
  a : Q
  s : ℚ
  rad : ℚ

noncomputable def Row.face (r : Row) : Face :=
  ⟨lift r.a,r.s * Real.sqrt r.rad⟩

def Row.Valid (r : Row) : Prop := 0 ≤ r.rad

structure Root where
  u : Q
  v : Q
  w : Q
  A : ℚ
  B : ℚ
  E : ℚ
  F : ℚ

def coeff (r t : Row) (s : ℚ) : Root :=
  let w := cross r.a t.a
  let D := dot w w
  let u := (r.s / D) • cross t.a w
  let v := (t.s / D) • cross w r.a
  ⟨u,v,s • w,r.rad,t.rad,(1-dot u u*r.rad-dot v v*t.rad)/D,-2*dot u v/D⟩

noncomputable def Root.delta (z : Root) : ℝ := z.E + z.F * Real.sqrt ((z.A:ℝ)*z.B)
noncomputable def Root.point (z : Root) : V :=
  Real.sqrt z.A • lift z.u + Real.sqrt z.B • lift z.v + Real.sqrt z.delta • lift z.w

theorem lift_dot (a b : Q) : (dot a b : ℝ) = ⟪lift a,lift b⟫_ℝ := by
  simp [dot,lift,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem lift_smul (k : ℚ) (a : Q) : lift (k • a) = (k:ℝ) • lift a := by
  ext i
  simp [lift]

theorem lift_cross (a b : Q) : lift (cross a b) = cp (lift a) (lift b) := by
  ext i
  fin_cases i <;> simp [cross,lift,cp]

assert_kernel_only lift_dot
assert_kernel_only lift_smul
assert_kernel_only lift_cross
end TetraStereo.Combinatorics.Universal.Patch
