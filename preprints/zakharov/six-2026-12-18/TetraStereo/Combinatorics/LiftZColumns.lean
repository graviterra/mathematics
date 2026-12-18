import TetraStereo.Combinatorics.LiftZRest

/-! Four compressed columns in model 8. A root digit is 3 times a face
center plus the opposite vertex. A column digit is the weight at 2i+j
with j fixed, read in increasing i and omitting i=j. -/
namespace Zakharov.Family.LiftZ.Columns

def o (a : ℕ) := a/3
def v (a : ℕ) := a%3
def m (a : ℕ) := o a + v a
def A (x : ℕ) := x%3
def B (x : ℕ) := x/3%3
def C (x : ℕ) := x/9
def S (x : ℕ) := A x + B x + C x

def col (a b c x : ℕ) : Bool :=
  let g := o a + o b + o c + S x
  (B x + C x + o a ≤ 4) && (A x + C x + o b ≤ 4) &&
  (A x + B x + o c ≤ 4) && g ≤ 9 &&
  (g != 9 || ((2*A x + o b + o c)%3 == 0 &&
    (2*B x + o a + o c)%3 == 0 && (2*C x + o a + o b)%3 == 0))

def edge (a b x y : ℕ) : Bool := v a + v b + x + y ≤ 4

def face (a b c d ab ac ba bc ca cb : ℕ) : Bool :=
  let f := v a + v b + v c + o d + ab + ac + ba + bc + ca + cb
  f ≤ 9 && (f != 9 ||
    ((2*(ab+ac)+ba+ca+o d)%3 == 0 && (2*(ba+bc)+ab+cb+o d)%3 == 0))

def forms (a b c d x y z w : ℕ) : Bool :=
  a == 6 && b == 6 && c == 6 &&
  ((d == 6 && x == 13 && y == 13 && z == 13 && w == 13) ||
   (d == 8 && ((x == 4 && y == 13 && z == 13 && w == 2) ||
      (x == 13 && y == 4 && z == 13 && w == 6) ||
      (x == 13 && y == 13 && z == 4 && w == 18))))

def finals (a b c d x y z w : ℕ) : Bool :=
  !(face a b d c (A y) (A w) (A x) (B w) (C x) (C y)) ||
  !(face a c d b (A z) (A w) (B x) (C w) (C x) (C z)) ||
  !(face b c d a (B z) (B w) (B y) (C w) (C y) (C z)) ||
  forms a b c d x y z w

def roots (a b c d : ℕ) := m a + m b + m c + m d
def options (a b c : ℕ) := (List.range 27).filter (col a b c)
def top (a b c : ℕ) := ((options a b c).map S).foldr max 0

def branch (a b c d : ℕ) : Bool :=
  let t := roots a b c d
  let f := top b c d
  let g := top a c d
  let h := top a b d
  let i := top a b c
  v a + v b + v c + v d + 4 > o a + o b + o c + o d ||
  t+f+g+h+i < 20 ||
  (options b c d).all fun x =>
    t+S x+g+h+i < 20 ||
    (options a c d).all fun y =>
      !(edge a b (A y) (A x)) || t+S x+S y+h+i < 20 ||
      (options a b d).all fun z =>
        !(edge a c (A z) (B x)) || !(edge b c (B z) (B y)) ||
        t+S x+S y+S z+i < 20 ||
        !(face a b c d (A y) (A z) (A x) (B z) (B x) (B y)) ||
        (options a b c).all fun w =>
          t+S x+S y+S z+S w != 20 ||
          !(edge a d (A w) (C x)) || !(edge b d (B w) (C y)) ||
          !(edge c d (C w) (C z)) || finals a b c d x y z w

def sector (a : ℕ) := (List.range 9).all fun b => b < a ||
  (List.range 9).all fun c => c < b ||
    (List.range 9).all fun d => d < c || branch a b c d

set_option maxHeartbeats 12000000 in
theorem test : sector 6 = true := by decide +kernel

assert_kernel_only test
end Zakharov.Family.LiftZ.Columns
