import TetraStereo.Combinatorics.UniversalAtlasHeight
import TetraStereo.Combinatorics.UniversalAtlasAvailable

/-!
# A missing squared separation through a measured triangle

The product of the two signed heights (in determinant units) is affine
in the missing entry. Its square is already known. Normalize to a monic
quadratic, retaining rational coefficients even for irrational heights.
Only the specified local rows enter the calculation.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

open scoped InnerProductSpace
variable {I : Type}

structure View (I : Type) where
  a : I
  b : I
  c : I

structure Equation where
  mid : ℚ
  rad : ℚ
  deriving DecidableEq, Repr

def Equation.Holds (e : Equation) (d : ℝ) : Prop :=
  (d - (e.mid : ℝ))^2 = (e.rad : ℝ)

variable (D : I → I → ℚ) (v : View I)

def g (i j : I) : ℚ := (D v.a i + D v.a j - D i j)/2

def scale : ℚ := (g D v v.b v.b * g D v v.c v.c - g D v v.b v.c * g D v v.c v.b)/2

def offset (i j : I) : ℚ :=
  scale D v * (D v.a i + D v.a j) -
    g D v v.b v.b * g D v v.c j * g D v v.c i +
    g D v v.b v.c * g D v v.c j * g D v v.b i +
    g D v v.b j * (g D v v.c v.b * g D v v.c i - g D v v.c v.c * g D v v.b i)

def equation (i j : I) : Equation :=
  ⟨offset D v i j / scale D v, offset D v i i * offset D v j j / (scale D v)^2⟩

def base := [v.a,v.b,v.c]
def sites (i j : I) := [v.a,v.b,v.c,i,j]

variable {D v} {i j : I} {p : I → V}

def Reads (D : I → I → ℚ) (v : View I) (i j : I) (p : I → V) :=
  ∀ x ∈ base v, ∀ y ∈ sites v i j, table p x y = (D x y : ℝ)

theorem Reads.product (h : Reads D v i j p)
    {x y : I} (hx : x ∈ sites v i j) (hy : y ∈ sites v i j) :
    vol p v.a v.b v.c x * vol p v.a v.b v.c y =
      (offset D v x y : ℝ) - (scale D v : ℝ) * table p x y := by
  have row (u) (hu : u ∈ base v) (w) (hw : w ∈ sites v i j) :
      (g D v u w : ℝ) = gram p v.a u w := by
    have mem : u ∈ sites v i j := by simp [base] at hu; simp [sites]; tauto
    unfold g
    push_cast
    rw [← h _ List.mem_cons_self u mem,← h _ List.mem_cons_self w hw,← h u hu w hw]
    linarith only [polar p v.a u w]
  have b := row v.b (by simp [base])
  have c := row v.c (by simp [base])
  have hb : v.b ∈ sites v i j := by simp [sites]
  have hc : v.c ∈ sites v i j := by simp [sites]
  unfold offset scale
  push_cast
  simp only [b _ hb,b _ hc,c _ hb,c _ hc,b _ hx,b _ hy,c _ hx,c _ hy,
    ← h _ List.mem_cons_self _ hx,← h _ List.mem_cons_self _ hy]
  rw [polar p v.a x y]
  unfold vol volumeAt Height.gram
  rw [HexagonOrbit.mixed_gram,real_inner_comm (p x-p v.a) (p v.c-p v.a),
    real_inner_comm (p x-p v.a) (p v.b-p v.a)]
  ring

theorem Reads.square (h : Reads D v i j p) {x : I} (hx : x ∈ sites v i j) :
    vol p v.a v.b v.c x ^ 2 = (offset D v x x : ℝ) := by
  rw [sq,h.product hx hx]
  simp [table]

private theorem normalize {x y d a k : ℝ} (hk : k ≠ 0) (e : x*y = a-k*d) :
    (d-a/k)^2 = x^2*y^2/k^2 := by
  rw [← mul_pow,e]
  field_simp
  ring

theorem Reads.holds (h : Reads D v i j p) (nz : scale D v ≠ 0) :
    (equation D v i j).Holds (table p i j) := by
  have hi : i ∈ sites v i j := by simp [sites]
  have hj : j ∈ sites v i j := by simp [sites]
  simp only [Equation.Holds,equation,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
    ← h.square hi,← h.square hj]
  exact normalize (by exact_mod_cast nz) (h.product hi hj)

assert_kernel_only Reads.product
assert_kernel_only Reads.square
assert_kernel_only Reads.holds
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
