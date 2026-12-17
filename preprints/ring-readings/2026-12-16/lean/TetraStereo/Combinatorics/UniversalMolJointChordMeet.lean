import TetraStereo.Combinatorics.UniversalMolJointChord

/-!
# Rationality from two distinct local equations

Two different monic quadratics over the rationals have at most one
common real root. Subtraction recovers its value. In particular every
calibrated triangle around an irrational chord has the very same
equation, even if the triangles have no common vertices.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

namespace Equation

variable {e f : Equation} {d : ℝ}

def candidate (e f : Equation) : ℚ :=
  (e.mid^2 - e.rad - (f.mid^2 - f.rad)) / (2 * (e.mid - f.mid))

theorem deduce (a : e.Holds d) (b : f.Holds d) (ne : e ≠ f) :
    d = (candidate e f : ℝ) := by
  have mid : e.mid ≠ f.mid := by
    intro h
    have r : (e.rad : ℝ) = (f.rad : ℝ) := by
      rw [← a,← b,h]
    have eq : e.rad = f.rad := Rat.cast_injective r
    cases e; cases f
    exact ne (by simp_all)
  have nz : (e.mid : ℝ) ≠ (f.mid : ℝ) := by exact_mod_cast mid
  unfold candidate
  push_cast
  rw [eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr nz))]
  unfold Holds at a b
  linarith only [a,b]

def fits (e : Equation) (q : ℚ) : Bool := decide ((q-e.mid)^2 = e.rad)

theorem fits_iff (e : Equation) (q : ℚ) :
    e.fits q = true ↔ e.Holds q := by
  rw [fits,decide_eq_true_eq,Holds]
  norm_cast

theorem meet_iff (ne : e ≠ f) :
    e.Holds d ∧ f.Holds d ↔ d = (candidate e f : ℝ) ∧
      e.fits (candidate e f) = true ∧ f.fits (candidate e f) = true := by
  rw [fits_iff,fits_iff]
  constructor
  · rintro ⟨a,b⟩
    have eq := deduce a b ne
    exact ⟨eq,eq ▸ a,eq ▸ b⟩
  rintro ⟨rfl,a,b⟩
  exact ⟨a,b⟩

theorem Holds.rational_iff (a : e.Holds d) :
    (∃ q : ℚ, d = q) ↔ ∃ t : ℚ, e.rad = t^2 := by
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q-e.mid,?_⟩
    unfold Holds at a
    exact_mod_cast a.symm
  rintro ⟨t,h⟩
  unfold Holds at a
  rw [h,Rat.cast_pow] at a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with l|r
  · exact ⟨e.mid+t,by push_cast; linarith⟩
  exact ⟨e.mid-t,by push_cast; linarith⟩

theorem shared (a : e.Holds d) (b : f.Holds d) (ns : ¬ ∃ t : ℚ, e.rad = t^2) :
    e = f := by
  by_contra ne
  exact ns (a.rational_iff.mp ⟨_,deduce a b ne⟩)

end Equation

theorem same_equation {I : Type} {D E : I → I → ℚ} {u v : View I} {p : I → V}
    {i j : I} (h : Reads D u i j p) (k : Reads E v i j p)
    (a : scale D u ≠ 0) (b : scale E v ≠ 0)
    (ns : ¬ ∃ t : ℚ, (equation D u i j).rad = t^2) :
    equation D u i j = equation E v i j :=
  Equation.shared (h.holds a) (k.holds b) ns

assert_kernel_only Equation.deduce
assert_kernel_only Equation.fits_iff
assert_kernel_only Equation.meet_iff
assert_kernel_only Equation.Holds.rational_iff
assert_kernel_only Equation.shared
assert_kernel_only same_equation
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
