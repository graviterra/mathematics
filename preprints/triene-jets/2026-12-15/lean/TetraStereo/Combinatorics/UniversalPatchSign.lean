import TetraStereo.Combinatorics.UniversalPatchSignLinear

/-! # An exact rational test for the projected inequalities

Write α = a√A + b√B, z = d√D, X = AB. Then α² = p + q√X and z² = J.
The sign of α + z follows by comparing those squares. To include the
nested radical one more comparison is needed. Its difference of squares
is L + K√X + 2zα. Comparing (L + K√X)² with (2zα)² leaves a linear surd
in √X again. All signs, including zero, are retained before squaring.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Sign

/-- Sign of L + K√X + 2zα given sign tags for α and z. -/
def cross (u s : Tag) (p q X J L K : ℚ) : Tag :=
  combine (lin L K X) (prod (prod (rat 2) s) u)
    (lin (L^2 + K^2*X - 4*J*p) (2*L*K - 4*J*q) X)

variable {u s : Tag} {α z : ℝ}

theorem tracks_cross (p q X J L K : ℚ) (hu : Tracks u α) (hs : Tracks s z)
    (hx : 0 ≤ X) (hα : α^2 = (p : ℝ) + q * Real.sqrt X) (hz : z^2 = (J : ℝ)) :
    Tracks (cross u s p q X J L K) (((L : ℝ) + K * Real.sqrt X) + 2*z*α) := by
  have h2 : Tracks (rat 2) 2 := by simpa only [Rat.cast_ofNat] using tracks_rat 2
  unfold cross
  refine (tracks_lin L K X hx).combine ((h2.prod hs).prod hu) ((tracks_lin _ _ X hx).cast ?_)
  push_cast
  rw [mul_pow (2*z) α, mul_pow (2 : ℝ) z, hα, hz]
  linear_combination -(K : ℝ)^2 * Real.sq_sqrt (show 0 ≤ (X : ℝ) by exact_mod_cast hx)

/-- Sign of α + z + c√(E + F√X). -/
def calculate (u s : Tag) (p q X J c E F : ℚ) : Tag :=
  combine (combine u s (lin (p-J) q X)) (prod (rat c) (lin E F X).root)
    (cross u s p q X J (p + J - c^2*E) (q - c^2*F))

theorem tracks_calculate (p q X J c E F : ℚ) (hu : Tracks u α) (hs : Tracks s z)
    (hx : 0 ≤ X) (hα : α^2 = (p : ℝ) + q * Real.sqrt X) (hz : z^2 = (J : ℝ))
    (he : 0 ≤ (E : ℝ) + F * Real.sqrt X) :
    Tracks (calculate u s p q X J c E F)
      (α + z + c * Real.sqrt ((E : ℝ) + F * Real.sqrt X)) := by
  have diff : Tracks (lin (p-J) q X) (α^2 - z^2) := by
    refine (tracks_lin _ _ _ hx).cast ?_
    rw [hα, hz, Rat.cast_sub]
    ring
  unfold calculate
  refine (hu.combine hs diff).combine ((tracks_rat c).prod (tracks_lin E F X hx).root)
    ((tracks_cross p q X J _ _ hu hs hx hα hz).cast ?_)
  push_cast
  rw [mul_pow (c : ℝ), Real.sq_sqrt he]
  linear_combination -hα - hz

/-- Rational arithmetic only. Call `valid` to check the nested radicand first. -/
def nonneg (a A b B c E F d D : ℚ) : Bool :=
  (calculate (first a A b B) (term d D)
    (a^2*A + b^2*B) (2*a*b) (A*B) (d^2*D) c E F).up

theorem nonneg_iff (a A b B c E F d D : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (he : 0 ≤ (E : ℝ) + F * Real.sqrt ((A : ℝ)*B)) :
    nonneg a A b B c E F d D = true ↔
      0 ≤ (a : ℝ) * Real.sqrt A + b * Real.sqrt B +
        c * Real.sqrt ((E : ℝ) + F * Real.sqrt ((A : ℝ)*B)) + d * Real.sqrt D := by
  have hz : ((d : ℝ)*Real.sqrt D)^2 = (↑(d^2*D : ℚ) : ℝ) := by
    push_cast
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hd)]
  have he' : 0 ≤ (E : ℝ) + F * Real.sqrt (↑(A*B) : ℝ) := by
    simpa only [Rat.cast_mul] using he
  have h := tracks_calculate _ _ _ _ c E F (tracks_first a A b B ha hb)
    (tracks_term d D) (mul_nonneg ha hb) (first_sq a A b B ha hb) hz he'
  refine (h.cast ?_).1
  rw [Rat.cast_mul]
  ring

assert_kernel_only tracks_cross
assert_kernel_only tracks_calculate
assert_kernel_only nonneg_iff

end TetraStereo.Combinatorics.Universal.Patch.Sign
