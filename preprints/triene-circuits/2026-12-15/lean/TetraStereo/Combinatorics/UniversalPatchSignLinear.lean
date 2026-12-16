import TetraStereo.Combinatorics.UniversalPatchSignOrder

/-! # Rational signs for linear surds

A coefficient may be negative or zero. Two initial terms can be compared
by rational squares. Their squared sum belongs to the span of 1 and √(AB).
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Sign

theorem Tracks.cast {p : Tag} {x y : ℝ} (h : Tracks p x) (e : x = y) : Tracks p y :=
  e ▸ h

def term (d D : ℚ) : Tag := prod (rat d) (rat D).root

theorem tracks_term (d D : ℚ) : Tracks (term d D) ((d : ℝ)*Real.sqrt D) :=
  (tracks_rat d).prod (tracks_rat D).root

def lin (p q X : ℚ) : Tag :=
  combine (rat p) (term q X) (rat (p^2 - q^2*X))

theorem tracks_lin (p q X : ℚ) (hx : 0 ≤ X) :
    Tracks (lin p q X) ((p : ℝ) + q * Real.sqrt X) := by
  unfold lin
  refine (tracks_rat p).combine (tracks_term q X) ((tracks_rat _).cast ?_)
  push_cast
  rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hx)]

def first (a A b B : ℚ) : Tag :=
  combine (term a A) (term b B) (rat (a^2*A - b^2*B))

theorem tracks_first (a A b B : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Tracks (first a A b B) ((a : ℝ)*Real.sqrt A + b * Real.sqrt B) := by
  unfold first
  refine (tracks_term a A).combine (tracks_term b B) ((tracks_rat _).cast ?_)
  push_cast
  rw [mul_pow, mul_pow, Real.sq_sqrt (by exact_mod_cast ha), Real.sq_sqrt (by exact_mod_cast hb)]

theorem first_sq (a A b B : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ((a : ℝ)*Real.sqrt A + b * Real.sqrt B)^2 =
      (↑(a^2*A + b^2*B : ℚ) : ℝ) + (↑(2*a*b : ℚ) : ℝ) * Real.sqrt (↑(A*B) : ℝ) := by
  have ha' : 0 ≤ (A : ℝ) := by exact_mod_cast ha
  have hb' : 0 ≤ (B : ℝ) := by exact_mod_cast hb
  push_cast
  rw [Real.sqrt_mul ha']
  linear_combination (a : ℝ)^2 * Real.sq_sqrt ha' + (b : ℝ)^2 * Real.sq_sqrt hb'

/-- Check the nested radicand in rational arithmetic. -/
def valid (A B E F : ℚ) : Bool := (lin E F (A*B)).up

theorem valid_iff (A B E F : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    valid A B E F = true ↔ 0 ≤ (E : ℝ) + F * Real.sqrt ((A : ℝ)*B) := by
  simpa only [Rat.cast_mul] using (tracks_lin E F (A*B) (mul_nonneg ha hb)).1

assert_kernel_only tracks_term
assert_kernel_only tracks_lin
assert_kernel_only tracks_first
assert_kernel_only first_sq
assert_kernel_only valid_iff

end TetraStereo.Combinatorics.Universal.Patch.Sign
