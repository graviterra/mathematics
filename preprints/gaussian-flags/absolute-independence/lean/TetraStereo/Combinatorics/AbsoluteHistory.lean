import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Counts in the integral repair and the use of a common sum flag. -/
namespace Graviterra.History

/-- Empty and full scalar counts and singletons and pairs (per label) from
    the balanced copy requirements in the deleted-point construction. -/
theorem weights {a b c a' b' c' : ℕ}
    (e : c+7*a+4*b = 2*(6*a+4*b))
    (f : c'+7*a'+4*b' = 2*(6*a'+4*b'))
    (s : 2*a+b+2*b' = 2*(b+2*b'))
    (p : 2*a'+b'+2*b = 2*(b'+2*b)) :
    ∃ m n : ℕ, a = m+2*n ∧ b = 2*m ∧ c = 13*m+10*n ∧
      a' = 2*m+n ∧ b' = 2*n ∧ c' = 10*m+13*n ∧
      21*(a+b+a'+b')+c+c' = 128*(m+n) := by
  refine ⟨b/2, b'/2, ?_⟩
  omega

/-- Each type has exactly equal multiplicities in the two halves.
    The five arguments are empty, single, pair, full, and triangle. -/
def ambient (a b c a' b' c' : ℕ) :=
  (c+7*a+4*b, 2*a+b+2*b', 2*a'+b'+2*b, c'+7*a'+4*b', 4*(a+b+a'+b'))

def twiceInside (a b a' b' c' : ℕ) :=
  (2*(6*a+4*b), 2*(b+2*b'), 2*(2*a'), 2*(c'+a'), 2*(b+4*a'+3*b'))

theorem halves (m n : ℕ) :
    let a := m+2*n
    let b := 2*m
    let c := 13*m+10*n
    let a' := 2*m+n
    let b' := 2*n
    let c' := 10*m+13*n
    ambient a b c a' b' c' = twiceInside a b a' b' c' ∧
    ambient a b c a' b' c' =
      (28*m+24*n,4*m+8*n,8*m+4*n,24*m+28*n,20*(m+n)) := by
  simp only [ambient, twiceInside, Prod.mk.injEq]
  repeat' first | apply And.intro | ring

theorem ranks (m n : ℕ) :
    let single := 4*m+8*n
    let pair := 8*m+4*n
    let full := 24*m+28*n
    let triangle := 20*(m+n)
    full+2*pair+single+triangle = 64*(m+n) ∧
    full+pair = 32*(m+n) ∧
    3*pair+3*single+2*triangle = 76*(m+n) ∧
    2*(12*m+14*n) = full ∧
    2*(50*m+52*n) = 128*(m+n)-(28*m+24*n) := by
  dsimp only
  omega

theorem outside (x y : ℝ) : (x/2)*y = (x*y)/2 := by ring

/-- Quartile data on the self-dual model. -/
theorem histories :
    let b : ℝ := 13/64
    let s : ℝ := 3/64
    let t : ℝ := 5/32
    let gateB := b/8
    let gateD := (3*(1/2)+3*(3/4)+(1-b))/8
    let digitB := b*b
    let digitD := 3*s*(1/2+3/4)+b*(1-b)+t*(3/2-b)
    digitB = 169/4096 ∧ gateB = 13/512 ∧
      digitD = 2213/4096 ∧ gateD = 291/512 ∧
      (gateD-gateB)-(digitD-digitB) = 45/1024 := by
  norm_num

/-- Retain the true overlap qb-a in all three concurrent triples. -/
theorem retain {b δ a c j h : ℝ}
    (low : b-3*(δ-a) ≤ j)
    (high : j ≤ b/2+h-c)
    (contained : b/2-a ≤ c) :
    b-3*δ+2*a ≤ h := by linarith

theorem tail_budget {d α β u v a z : ℝ}
    (defect : d = α+β)
    (direct : 1/8+3*u+2*a ≤ (11/2)*α + (3/2)*β)
    (dual : 1/8+3*v+2*z ≤ (11/2)*β + (3/2)*α)
    (shared : 3*d/4 ≤ u+v) :
    1+8*(a+z) ≤ 19*d := by linarith

/-- H is the common intersection above the line threshold. Q is the
    one-input upper tail. The inputs here are rank estimates. -/
theorem residual {s Q H α a : ℝ}
    (low : s-3*s^2/2 ≤ H)
    (high : H/2 ≤ 2*(1/4-α)*(s-s^2)+2*a*(1-Q))
    (pos : 0 ≤ a) (q : 2*s^2 ≤ Q) :
    α*s-(α+1/8)*s^2 ≤ a*(1-2*s^2) := by
  linarith only [low, high, mul_le_mul_of_nonneg_left q pos]

theorem envelope {s d α β a z : ℝ}
    (h : 1+8*(a+z) ≤ 19*d) (defect : d = α+β)
    (lo : 0 ≤ s) (hi : s ≤ 1/2)
    (p : α*s-(α+1/8)*s^2 ≤ a*(1-2*s^2))
    (r : β*s-(β+1/8)*s^2 ≤ z*(1-2*s^2)) :
    0 ≤ 19*d-1-8*d*s+(4-30*d)*s^2 := by
  have e : 0 ≤ 1-2*s^2 := by nlinarith
  subst d
  linarith only [p,r,mul_le_mul_of_nonneg_right h e]

theorem optimize {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 1/10)
    (bound : ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 →
      0 ≤ 19*d-1-8*d*s+(4-30*d)*s^2) :
    293*d^2-53*d+2 ≤ 0 := by
  have hp : 0 < 4-30*d := by linarith
  let s := 4*d/(4-30*d)
  have e : s*(4-30*d) = 4*d := div_mul_cancel₀ _ hp.ne'
  have a : 0 ≤ s := div_nonneg (by linarith) hp.le
  have b : s ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have k := mul_nonneg (bound s a b) hp.le
  linarith only [k, congrArg (fun t : ℝ => t^2) e,
    congrArg (fun t : ℝ => 8*d*t) e]

end Graviterra.History

#print axioms Graviterra.History.weights
#print axioms Graviterra.History.halves
#print axioms Graviterra.History.histories
#print axioms Graviterra.History.residual
#print axioms Graviterra.History.envelope
#print axioms Graviterra.History.optimize
