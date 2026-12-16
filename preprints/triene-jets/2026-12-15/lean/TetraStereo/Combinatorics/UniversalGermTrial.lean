import TetraStereo.Combinatorics.UniversalGermSign
import TetraStereo.Combinatorics.UniversalGermRows

/-! # A rational interval preserving one moving candidate

Only A, B, E and the tested row's own radicand can vary. Even at
degenerate pairs the total rational formulas have this property.
The geometric gate still rejects parallel normals.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Germ

def height (r : Moving) := line r.base r.rate

def center (j : Job) := trial (sample 0 j)

def denom (j : Job) : ℚ :=
  let w := cross j.1.1.a j.1.2.a
  dot w w

/-- Coefficients of the affine function E in the outer radicand. -/
def outer (j : Job) : P :=
  let a := j.1.1
  let b := j.1.2
  let z := center j
  let u := dot z.u z.u
  let v := dot z.v z.v
  line ((1-u*a.base-v*b.base)/denom j) ((-u*a.rate-v*b.rate)/denom j)

theorem ev_height (r : Moving) (x : ℚ) : ev x (height r) = (Moving.get x r).rad :=
  ev_line x _ _

theorem ev_outer (j : Job) (x : ℚ) : ev x (outer j) = (trial (sample x j)).E := by
  let a := j.1.1
  let b := j.1.2
  let z := center j
  let u := dot z.u z.u
  let v := dot z.v z.v
  have form (a b c d f g h : ℚ) :
      (1-a*c-b*d)/h + (-a*f-b*g)/h*x = (1-a*(c+f*x)-b*(d+g*x))/h := by ring
  rw [outer,ev_line]
  exact form u v a.base b.base a.rate b.rate (denom j)

def gateWidth (j : Job) :=
  validGap (height j.1.1) (height j.1.2) (outer j) (const (center j).F)

def rowWidth (j : Job) (r : Moving) :=
  let z := center j
  readGap (const (dot r.a z.u)) (height j.1.1) (const (dot r.a z.v)) (height j.1.2)
    (const (dot r.a z.w)) (outer j) (const z.F) (const (-r.s)) (height r)

theorem gate_pos (j : Job) : 0 < gateWidth j := validGap_pos _ _ _ _
theorem row_pos (j : Job) (r : Moving) : 0 < rowWidth j r := readGap_pos _ _ _ _ _ _ _ _ _

variable {x y : ℚ}

theorem gate_stable (j : Job) (hx : 0 < x) (hy : 0 < y)
    (u : x ≤ gateWidth j) (v : y ≤ gateWidth j) :
    gate (sample x j) = gate (sample y j) := by
  unfold gateWidth at u v
  have h := valid_stable _ _ _ _ hx hy u v
  simp only [ev_height,ev_outer,ev_const] at h
  exact congrArg (fun b => decide (0 < denom j) && b) h

theorem row_stable (j : Job) (r : Moving) (hx : 0 < x) (hy : 0 < y)
    (u : x ≤ rowWidth j r) (v : y ≤ rowWidth j r) :
    (trial (sample x j)).read (Moving.get x r) =
      (trial (sample y j)).read (Moving.get y r) := by
  unfold rowWidth at u v
  have h := read_stable _ _ _ _ _ _ _ _ _ hx hy u v
  simp only [ev_height,ev_outer,ev_const] at h
  exact h

assert_kernel_only ev_outer
assert_kernel_only gate_stable
assert_kernel_only row_stable
end TetraStereo.Combinatorics.Universal.Patch.Germ
