import TetraStereo.Combinatorics.UniversalTwistTriple
import TetraStereo.Combinatorics.UniversalTwistRaw

/-! # A rational test using a single least pair and no oriented angles -/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip UniversalStereo
open scoped InnerProductSpace

noncomputable def signed (x : ℝ) := x * |x|

noncomputable def signedDot (x y : V) :=
  ⟪x,y⟫_ℝ * |⟪x,y⟫_ℝ| / (‖x‖^2 * ‖y‖^2)

theorem signedDot_eq (x y : V) :
    signedDot x y = signed ⟪unit x,unit y⟫_ℝ := by
  rw [signedDot,signed,dotUnit,abs_div,
    abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)),div_mul_div_comm]
  congr 1
  ring

theorem signed_add (x y : ℝ) : 0 < signed x + signed y ↔ 0 < x+y := by
  have e : signed (-x) = -signed x := by simp [signed]
  have g : signed (-x) < signed y ↔ -x < y := Band.strict_signed.lt_iff_lt
  rw [e] at g
  constructor <;> intro h
  · linarith only [g.mp (by linarith)]
  linarith only [g.mpr (by linarith)]

theorem signed_sign (x y : ℝ) :
    (0 < signed x + signed y ↔ 0 < x+y) ∧
    (signed x + signed y = 0 ↔ x+y = 0) ∧ (signed x + signed y < 0 ↔ x+y < 0) := by
  have p := signed_add x y
  have m := signed_add (-x) (-y)
  rw [show signed (-x) = -signed x by simp [signed],
    show signed (-y) = -signed y by simp [signed],← neg_add,← neg_add,neg_pos,neg_pos] at m
  refine ⟨p,?_,m⟩
  constructor <;> intro e
  · exact le_antisymm (not_lt.mp (by rw [← p,e]; exact lt_irrefl _))
      (not_lt.mp (by rw [← m,e]; exact lt_irrefl _))
  exact le_antisymm (not_lt.mp (by rw [p,e]; exact lt_irrefl _))
    (not_lt.mp (by rw [m,e]; exact lt_irrefl _))

variable {ι : Type} [Fintype ι] [Nonempty ι] {axis : V} {r : ι → V} {x y : ι}

theorem signed_cut (ne : axis ≠ 0) (n : ∀ i, r i ≠ 0)
    (o : ∀ i, ⟪axis,r i⟫_ℝ = 0)
    (least : ∀ i j, signedDot (r x) (r y) ≤ signedDot (r i) (r j)) (q : ℝ) :
    Good axis r q ↔ signed (2*q-1) ≤ signedDot (r x) (r y) ∧
      ∀ i, 0 < signedDot (r x) (r i) + signedDot (r y) (r i) := by
  have le (a b : ℝ) : signed a ≤ signed b ↔ a ≤ b := Band.strict_signed.le_iff_le
  simp only [signedDot_eq,le] at least
  simp only [signedDot_eq,le,signed_add]
  have w : Worst (fun i => unit (r i)) x y := least
  rw [Good,and_iff_right ne,and_iff_right n]
  exact w.cut ne (fun i => normUnit (n i)) (fun i => orthUnit (o i))

assert_kernel_only signed_sign
assert_kernel_only signed_cut
end TetraStereo.Combinatorics.Universal.Twist
