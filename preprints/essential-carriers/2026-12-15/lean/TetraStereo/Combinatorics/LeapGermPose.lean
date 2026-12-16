import TetraStereo.Combinatorics.LeapGermGrid

/-! # Rational coordinates of the chain

The local order is A, B, R, U, T, L, L', R'. Each origin is the global
position of vertex L on a grid ring. The zeroth grid link starts at the
anchor L and every subsequent link starts at the previous grid R.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm

def gx {K : Type} [Field K] (p : K) := (10*(1-p^2)-4*p)/(1+p^2)
def gy {K : Type} [Field K] (p : K) := (2*(1-p^2)+20*p)/(1+p^2)

abbrev Q := Fin 3 → ℚ
def Z : Q := ![0,0,1]

def localPose (a b : Q) (h : ℚ) : Fin 8 → Q :=
  ![0,a,(3/2:ℚ) • a + b,a+(2:ℚ) • b,(2:ℚ) • b,(-1/2:ℚ) • a + b,
    (-1/2:ℚ) • a - b + h • Z,(3/2:ℚ) • a - b]

def anchor : Fin 8 → Q := localPose (-Z) ![0,13/15,0] 0
def pq (n i : ℕ) : ℚ := -(i:ℚ) * (1/(5*((n:ℚ)-1)))
def axis (p : ℚ) : Q := ![-2*gy p/19,2*gx p/19,0]
def side (p : ℚ) : Q := ![-19*gx p/208,-19*gy p/208,0]
def grid (n : ℕ) (v : ℚ) (i : ℕ) := localPose (axis (pq n i)) (side (pq n i)) (19*v/2)

def origin (n : ℕ) (v : ℚ) : ℕ → Q
  | 0 => anchor 5 + Z
  | i+1 => origin n v i + (grid n v i 2 - grid n v i 5) + Z

def pose (n : ℕ) (v : ℚ) : Option (Fin n) → Fin 8 → Q
  | none => anchor
  | some i => fun j => origin n v i.val + (grid n v i.val j - grid n v i.val 5)

variable {n : ℕ}

theorem pq_eq (i : Fin n) : (pq n i.val : ℝ) = param i := by
  unfold pq param delta
  push_cast
  rfl

theorem grid_left (v : ℚ) (i : Fin n) : pose n v (some i) 5 = origin n v i.val := by
  simp [pose]

theorem first_link (v : ℚ) (i : Fin n) (hi : i.val = 0) :
    pose n v (some i) 5 = pose n v none 5 + Z := by
  rw [grid_left,hi]
  rfl

theorem next_link (v : ℚ) (i j : Fin n) (e : j.val = i.val+1) :
    pose n v (some j) 5 = pose n v (some i) 2 + Z := by
  rw [grid_left,e]
  rfl

assert_kernel_only pq_eq
assert_kernel_only first_link
assert_kernel_only next_link
end TetraStereo.Combinatorics.Universal.LeapGerm
