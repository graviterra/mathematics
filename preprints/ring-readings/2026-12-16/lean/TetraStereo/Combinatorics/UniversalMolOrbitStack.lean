import TetraStereo.Combinatorics.UniversalAtlasHeight

/-! # A chain of triangular layers with independent signed increments

One ordered tetrahedron fixes the coordinate frame. Every further
constraint is a squared distance on one layer or between consecutive
layers. No end-to-end range is prescribed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
open HexagonStrip Atlas.Height
noncomputable section
variable {n : ℕ}

abbrev Site (n : ℕ) := Option (Fin (n+1) × Fin 3)
abbrev Word (n : ℕ) := Fin n → Bool

def pin : V := !₂[0,0,-1]
def x (a : Fin 3) : ℝ := if a = 1 then 1 else 0
def y (a : Fin 3) : ℝ := if a = 2 then 1 else 0
def point (z : ℝ) (a : Fin 3) : V := !₂[x a,y a,z]
def gap (a b : Fin 3) : ℝ := (x a-x b)^2 + (y a-y b)^2

def step (r : Fin n → ℝ) (w : Word n) (i : Fin n) := if w i then -r i else r i
def z (r : Fin n → ℝ) (w : Word n) : Fin (n+1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 (fun i a => a + step r w i)

@[simp] theorem z_zero (r : Fin n → ℝ) (w : Word n) : z r w 0 = 0 := by
  simp [z]

theorem z_succ (r : Fin n → ℝ) (w : Word n) (i : Fin n) :
    z r w i.succ = z r w i.castSucc + step r w i := by
  simp [z]

def pose (r : Fin n → ℝ) (w : Word n) : Site n → V
  | none => pin
  | some (i,a) => point (z r w i) a

structure Closed (r : Fin n → ℝ) (p : Site n → V) : Prop where
  base : p none = pin
  first : ∀ a, p (some (0,a)) = point 0 a
  inner : ∀ i a b, table p (some (i,a)) (some (i,b)) = gap a b
  across : ∀ (i : Fin n) a b, table p (some (i.castSucc,a)) (some (i.succ,b)) =
    gap a b + r i ^ 2

assert_kernel_only z_succ
end
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge.Stack
