import TetraStereo.Combinatorics.UniversalPatchSignOrder

/-! # Rational coefficient lists and a sign-stable right neighborhood

Coefficients are in ascending order. Trailing zeros require no special
case. The first nonzero coefficient fixes the sign for sufficiently small
positive arguments, with a computable rational bound on that interval.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Germ

abbrev P := List ℚ

def ev (x : ℚ) : P → ℚ
  | [] => 0
  | a :: p => a + ev x p * x

def const (a : ℚ) : P := [a]
def line (a b : ℚ) : P := [a,b]

def add : P → P → P
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: add p q

def scale (a : ℚ) (p : P) : P := p.map (a * ·)
def sub (p q : P) : P := add p (scale (-1) q)

def mul : P → P → P
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def sq (p : P) : P := mul p p

@[simp] theorem ev_const (x a : ℚ) : ev x (const a) = a := by simp [const,ev]

@[simp] theorem ev_line (x a b : ℚ) : ev x (line a b) = a + b*x := by simp [line,ev]

@[simp] theorem ev_add (x : ℚ) (p q : P) : ev x (add p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q => rw [add,ev,ih,ev,ev]; ring

@[simp] theorem ev_scale (x a : ℚ) (p : P) : ev x (scale a p) = a * ev x p := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih =>
    change ev x ((a*b) :: scale a p) = _
    rw [ev,ih,ev]
    ring

@[simp] theorem ev_sub (x : ℚ) (p q : P) : ev x (sub p q) = ev x p - ev x q := by
  rw [sub,ev_add,ev_scale]
  ring

@[simp] theorem ev_mul (x : ℚ) (p q : P) : ev x (mul p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih =>
    rw [mul,ev_add,ev_scale,ev,ih,ev]
    ring

@[simp] theorem ev_sq (x : ℚ) (p : P) : ev x (sq p) = (ev x p)^2 := by
  rw [sq,ev_mul,pow_two]

def mass : P → ℚ
  | [] => 0
  | a :: p => |a| + mass p

def gap : P → ℚ
  | [] => 1
  | a :: p => if a = 0 then gap p else min 1 (|a| / (1 + mass p))

theorem mass_nonneg (p : P) : 0 ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (abs_nonneg a) ih

theorem ev_bound (p : P) {x : ℚ} (hx : 0 ≤ x) (one : x ≤ 1) : |ev x p| ≤ mass p := by
  induction p with
  | nil => simp [ev,mass]
  | cons a p ih =>
    rw [ev,mass]
    apply (abs_add_le _ _).trans
    apply add_le_add_right
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_of_le_one_right (abs_nonneg _) one).trans ih

theorem gap_pos (p : P) : 0 < gap p := by
  induction p with
  | nil => exact zero_lt_one
  | cons a p ih =>
    rw [gap]
    split
    · exact ih
    next ha =>
      exact lt_min zero_lt_one (div_pos (abs_pos.mpr ha)
        (add_pos_of_pos_of_nonneg zero_lt_one (mass_nonneg p)))

theorem gap_le_one (p : P) : gap p ≤ 1 := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [gap]
    split
    · exact ih
    exact min_le_left _ _

private theorem rat_mul (u : ℚ) {x : ℚ} (hx : 0 < x) :
    Sign.rat (u*x) = Sign.rat u := by
  rcases lt_trichotomy u 0 with h | h | h
  · have f := mul_neg_of_neg_of_pos h hx
    simp [Sign.rat,f.le,h.le,not_le.mpr f,not_le.mpr h]
  · simp [h]
  have f := mul_pos h hx
  simp [Sign.rat,f.le,h.le,not_le.mpr f,not_le.mpr h]

private theorem rat_head {a x : ℚ} (p : P) (ha : a ≠ 0) (hx : 0 < x)
    (g : x ≤ gap (a :: p)) : Sign.rat (ev x (a :: p)) = Sign.rat a := by
  rw [gap,if_neg ha,le_min_iff] at g
  have small : |ev x p * x| < |a| := by
    have pos := add_pos_of_pos_of_nonneg (zero_lt_one : (0 : ℚ) < 1) (mass_nonneg p)
    have q := (le_div_iff₀ pos).mp g.2
    rw [abs_mul,abs_of_pos hx]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ev_bound p hx.le g.1) hx.le)
    linarith only [q,hx]
  rw [ev]
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h] at small
    have f : a + ev x p * x < 0 := by linarith only [(abs_lt.mp small).2]
    simp [Sign.rat,f.le,h.le,not_le.mpr f,not_le.mpr h]
  rw [abs_of_pos h] at small
  have f : 0 < a + ev x p * x := by linarith only [(abs_lt.mp small).1]
  simp [Sign.rat,f.le,h.le,not_le.mpr f,not_le.mpr h]

theorem stable (p : P) {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (a : x ≤ gap p) (b : y ≤ gap p) : Sign.rat (ev x p) = Sign.rat (ev y p) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    by_cases e : c = 0
    · subst c
      rw [gap,if_pos rfl] at a b
      rw [ev,ev,zero_add,zero_add,rat_mul _ hx,rat_mul _ hy]
      exact ih a b
    exact (rat_head p e hx a).trans (rat_head p e hy b).symm

theorem length_add (p q : P) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => rw [add,List.length_cons,List.length_cons,List.length_cons,ih]; omega

theorem length_sub (p q : P) : (sub p q).length = max p.length q.length := by
  simp [sub,length_add,scale]

theorem length_mul (p q : P) : (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul,length_add,scale,List.length_map,List.length_cons]
    omega

theorem length_sq (p : P) : (sq p).length ≤ p.length + p.length := length_mul p p

assert_kernel_only ev_const
assert_kernel_only ev_line
assert_kernel_only ev_add
assert_kernel_only ev_scale
assert_kernel_only ev_sub
assert_kernel_only ev_mul
assert_kernel_only ev_sq
assert_kernel_only mass_nonneg
assert_kernel_only ev_bound
assert_kernel_only gap_pos
assert_kernel_only gap_le_one
assert_kernel_only stable
assert_kernel_only length_add
assert_kernel_only length_sub
assert_kernel_only length_mul
assert_kernel_only length_sq
end TetraStereo.Combinatorics.Universal.Patch.Germ
