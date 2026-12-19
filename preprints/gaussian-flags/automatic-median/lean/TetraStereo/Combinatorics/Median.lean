import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The median test. The angle law for the Gaussian inputs and the
triangle comparison on rational disagreements are explicit hypotheses. -/
namespace Graviterra.Median
open Real
noncomputable section

def domain (t : ℚ) : Prop := 0 < t ∧ t ≤ 1/2

/-- Spectator probabilities for two events of equal size t differing on r. -/
theorem spectator {r t : ℚ} (ht : domain t) (hr : domain r) (small : r ≤ 2*t) :
    0 ≤ t-r/2 ∧ 0 ≤ r/2 ∧ 0 ≤ 1-t-r/2 ∧
    t-r/2 + r/2 + r/2 + (1-t-r/2) = 1 ∧
    t-r/2 + r/2 = t ∧ r/2 + r/2 = r := by
  unfold domain at ht hr
  obtain ⟨_,h⟩ := ht
  obtain ⟨h₁,h₂⟩ := hr
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

structure Data where
  angle : ℚ → ℝ
  dist : ℚ → ℝ
  rank : ℚ → ℝ
  theta : ∀ t, domain t → 0 ≤ angle t ∧ angle t ≤ π
  nonneg : ∀ t, domain t → 0 ≤ dist t
  gaussian : ∀ t, domain t → rank t = 1/2 - angle t / (2*π)
  metric : ∀ t, domain t → dist t ^ 2 = 2 - 2*cos (angle t)
  compare : ∀ r t, domain r → domain t → r ≤ 2*t → dist r ≤ 2*dist t

def sharp (s : Data) := ∀ ε : ℝ, 0 < ε → ∃ t, domain t ∧ 1/2 - ε < s.rank t

def smallChanges (s : Data) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ r, domain r → r ≤ δ → s.dist r < ε

lemma chord (s : Data) (t : ℚ) (h : domain t) :
    s.dist t ≤ s.angle t ∧ 2 * s.angle t ≤ π * s.dist t := by
  have a := s.theta t h
  have v : 0 ≤ s.angle t / 2 := by linarith [a.1]
  have w : s.angle t / 2 ≤ π / 2 := by linarith [a.2]
  have sinpos := sin_nonneg_of_nonneg_of_le_pi v (by linarith [pi_pos])
  have e : s.dist t = 2 * sin (s.angle t / 2) := by
    have aux := Real.cos_two_mul' (s.angle t / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at aux
    have p : s.dist t ^ 2 = (2 * sin (s.angle t / 2)) ^ 2 := by
      nlinarith only [aux,s.metric t h, Real.sin_sq_add_cos_sq (s.angle t / 2)]
    exact (sq_eq_sq₀ (s.nonneg t h) (by positivity)).mp p
  rw [e]
  constructor
  · linarith [Real.sin_le v]
  · have b := Real.mul_le_sin v w
    field_simp at b
    linarith

theorem criterion (s : Data) : sharp s ↔ smallChanges s := by
  constructor
  · intro h ε pos
    obtain ⟨t,ht,g⟩ := h (ε/(4*π)) (by positivity)
    rw [s.gaussian t ht] at g
    field_simp at g
    refine ⟨2*t,by linarith [ht.1],?_⟩
    intro r hr hrt
    linarith [(chord s t ht).1,s.compare r t hr ht hrt]
  · intro h ε pos
    obtain ⟨δ,hd,f⟩ := h (4*ε) (by positivity)
    let t := min δ (1/2)
    have ht : domain t := ⟨lt_min hd (by norm_num),min_le_right _ _⟩
    refine ⟨t,ht,?_⟩
    rw [s.gaussian t ht]
    have j := mul_lt_mul_of_pos_left (f t ht (min_le_left _ _)) pi_pos
    field_simp
    linarith [(chord s t ht).2]

end
end Graviterra.Median
#print axioms Graviterra.Median.spectator
#print axioms Graviterra.Median.chord
#print axioms Graviterra.Median.criterion
