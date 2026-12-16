import TetraStereo.Combinatorics.LeapGapRoot

/-! # Coefficient budgets for the nested radical test

A grade (c,n) at scale L certifies integer coefficient mass at most
c L^n. The numerical multipliers here also bound the intermediate
comparisons when their leading coefficients cancel.
-/
namespace TetraStereo.Combinatorics.Gap
noncomputable section

abbrev Fn := ℝ → ℝ

def Grade (L : ℝ) (c n : ℕ) (f : Fn) : Prop := Mass f ((c:ℝ)*L^n)

namespace Grade
variable {L : ℝ} {c n d m : ℕ} {f g : Fn}

theorem first (h : Mass f L) : Grade L 1 1 f := by simpa [Grade] using h

theorem up (h : Grade L c n f) (hl : 1 ≤ L) (hc : c ≤ d) (hn : n ≤ m) :
    Grade L d m f := by
  have : 0 ≤ L := zero_le_one.trans hl
  exact Mass.mono h (mul_le_mul (Nat.cast_le.mpr hc) (pow_le_pow_right₀ hl hn)
    (pow_nonneg this n) (Nat.cast_nonneg _))

theorem raise (h : Grade L c n f) (hl : 1 ≤ L) (m : ℕ) (hn : n ≤ m) :
    Grade L c m f := h.up hl le_rfl hn

theorem add (h : Grade L c n f) (k : Grade L d n g) :
    Grade L (c+d) n (fun x => f x + g x) := by
  rw [Grade,Nat.cast_add,add_mul]
  exact Mass.add h k

theorem sub (h : Grade L c n f) (k : Grade L d n g) :
    Grade L (c+d) n (fun x => f x - g x) := by
  rw [Grade,Nat.cast_add,add_mul]
  exact Mass.sub h k

theorem mul (h : Grade L c n f) (k : Grade L d m g) :
    Grade L (c*d) (n+m) (fun x => f x * g x) := by
  rw [Grade,Nat.cast_mul,pow_add,mul_mul_mul_comm]
  exact Mass.mul h k

theorem sq (h : Grade L c n f) : Grade L (c*c) (n+n) (fun x => f x ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem double (h : Grade L c n f) : Grade L (2*c) n (fun x => 2*f x) := by
  simpa only [two_mul] using h.add h

theorem quad (h : Grade L c n f) : Grade L (4*c) n (fun x => 4*f x) := by
  simpa only [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num,show (2:ℕ)*2 = 4 by decide]
    using h.double.double

end Grade

/-- The nine polynomial entries of one row test. Constants are allowed. -/
structure Test where
  A : Fn
  B : Fn
  T : Fn
  E : Fn
  F : Fn
  a : Fn
  b : Fn
  c : Fn
  d : Fn

namespace Test
variable (s : Test)

def W (t : ℝ) := s.A t * s.B t
def u (t : ℝ) := s.a t ^ 2 * s.A t + s.b t ^ 2 * s.B t
def v (t : ℝ) := 2*s.a t*s.b t
def g (t : ℝ) := s.d t ^ 2 * s.T t
def x (t : ℝ) := s.u t + s.g t - s.c t ^ 2 * s.E t
def y (t : ℝ) := s.v t - s.c t ^ 2 * s.F t
def p (t : ℝ) := s.x t ^ 2 + s.y t ^ 2 * s.W t - 4*s.g t*s.u t
def q (t : ℝ) := 2*s.x t*s.y t - 4*s.g t*s.v t
def disc (P Q : Fn) (t : ℝ) := P t ^ 2 - Q t ^ 2 * s.W t

structure Small (L : ℝ) : Prop where
  base : 1 ≤ L
  A : Mass s.A L
  B : Mass s.B L
  T : Mass s.T L
  E : Mass s.E L
  F : Mass s.F L
  a : Mass s.a L
  b : Mass s.b L
  c : Mass s.c L
  d : Mass s.d L

namespace Small
variable {s : Test} {L : ℝ} (h : s.Small L)
include h
open Grade

theorem W : Grade L 1 2 s.W := (first h.A).mul (first h.B)

theorem u : Grade L 2 3 s.u := ((first h.a).sq.mul (first h.A)).add
  ((first h.b).sq.mul (first h.B))

theorem v : Grade L 2 2 s.v := (first h.a).double.mul (first h.b)

theorem g : Grade L 1 3 s.g := (first h.d).sq.mul (first h.T)

theorem x : Grade L 4 3 s.x :=
  (h.u.add h.g).sub ((first h.c).sq.mul (first h.E))

theorem y : Grade L 3 3 s.y :=
  (h.v.raise h.base 3 (by decide)).sub ((first h.c).sq.mul (first h.F))

theorem p : Grade L 33 8 s.p :=
  ((h.x.sq.raise h.base 8 (by decide)).add (h.y.sq.mul h.W)).sub
    ((h.g.quad.mul h.u).raise h.base 8 (by decide))

theorem q : Grade L 32 6 s.q :=
  (h.x.double.mul h.y).sub ((h.g.quad.mul h.v).raise h.base 6 (by decide))

theorem disc_pq : Grade L 2113 16 (s.disc s.p s.q) :=
  h.p.sq.sub ((h.q.sq.mul h.W).raise h.base 16 (by decide))

theorem disc_xy : Grade L 25 8 (s.disc s.x s.y) :=
  (h.x.sq.raise h.base 8 (by decide)).sub (h.y.sq.mul h.W)

theorem disc_ugv : Grade L 13 6 (s.disc (fun t => s.u t - s.g t) s.v) :=
  (h.u.sub h.g).sq.sub (h.v.sq.mul h.W)

theorem disc_EF : Grade L 2 4 (s.disc s.E s.F) :=
  ((first h.E).sq.raise h.base 4 (by decide)).sub ((first h.F).sq.mul h.W)

theorem disc_ab : Grade L 2 3
    (fun t => s.a t ^ 2 * s.A t - s.b t ^ 2 * s.B t) :=
  ((first h.a).sq.mul (first h.A)).sub ((first h.b).sq.mul (first h.B))

end Small
end Test
assert_kernel_only Test.Small.disc_pq
assert_kernel_only Test.Small.disc_xy
assert_kernel_only Test.Small.disc_ugv
assert_kernel_only Test.Small.disc_EF
assert_kernel_only Test.Small.disc_ab
end
end TetraStereo.Combinatorics.Gap
