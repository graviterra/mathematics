import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! Algebra in the seven-reading gluing and separation arguments.
The rank metric, split flags and Gaussian hypotheses are supplied separately. -/
namespace Graviterra.Seven

inductive Point where
  | p | q | r | d | e | f | g
  deriving DecidableEq

open Point

def swapPQ : Point → Point
  | p => q | q => p | e => f | f => e | a => a
def swapQR : Point → Point
  | q => r | r => q | d => e | e => d | a => a
def addQ : Point → Point
  | p => d | d => p | e => g | g => e | a => a

/-- The seven labels, constructed from a single point by the three operations. -/
def label {A : Type*} (S T X : A → A) (a : A) : Point → A
  | p => a | q => S a | r => T (S a)
  | d => X a | e => T (X a) | f => S (T (X a))
  | g => X (T (X a))

structure Seed {A : Type*} (S T X : A → A) (a : A) : Prop where
  s2 : ∀ v, S (S v) = v
  t2 : ∀ v, T (T v) = v
  x2 : ∀ v, X (X v) = v
  st : ∀ v, S (T (S v)) = T (S (T v))
  sx : ∀ v, S (X (S v)) = X (S (X v))
  fixedP : T a = a
  fixedQ : X (S a) = S a
  fixedR : X (T (S a)) = T (S a)
  fixedF : X (S (T (X a))) = S (T (X a))

variable {A : Type*} {S T X : A → A} {a : A}

theorem fixedD (h : Seed S T X a) : S (X a) = X a := by
  calc
    _ = S (X (S (S a))) := by rw [h.s2]
    _ = X a := by rw [h.sx, h.fixedQ, h.s2]

theorem fixedG (h : Seed S T X a) : S (X (T (X a))) = X (T (X a)) := by
  have k := h.sx (S (T (X a)))
  rw [h.s2, h.fixedF, h.s2] at k
  exact k

/-- Only one remaining flag test for all three permutations on the seven labels. -/
theorem glue (h : Seed S T X a) :
    (∀ i, S (label S T X a i) = label S T X a (swapPQ i) ∧
          T (label S T X a i) = label S T X a (swapQR i) ∧
          X (label S T X a i) = label S T X a (addQ i)) ↔
      T (X (T (X a))) = X (T (X a)) := by
  constructor
  · intro hAll
    exact (hAll g).2.1
  · intro test i
    have tf : T (S (T (X a))) = S (T (X a)) := by
      rw [← h.st, fixedD h]
    cases i <;> simp only [swapPQ, swapQR, addQ, label, h.s2, h.t2, h.x2, h.st,
      h.fixedP, h.fixedQ, h.fixedR, h.fixedF, fixedD h, fixedG h, test, tf, and_self]

/-- The movement of a point is exactly the failure of two shears to commute there. -/
theorem singleTest (h : Seed S T X a) :
    T (X (T (X a))) = X (T (X a)) ↔
      (T ∘ X ∘ T) (X a) = X ((T ∘ X ∘ T) a) := by
  simp only [Function.comp_apply,h.fixedP]

section Separation
variable {G : Type*} [Group G]

structure RankMetric (G : Type*) [Group G] where
  d : G → G → ℝ
  symm : ∀ a b, d a b = d b a
  tri : ∀ a b c, d a c ≤ d a b + d b c
  iso : ∀ k a b, d (k * a * k⁻¹) (k * b * k⁻¹) = d a b

/-- The central commutator changes the first transport into its inverse. -/
theorem separation (D : RankMetric G) (x y u v : G)
    (fixY : y * u * y⁻¹ = u) (fixX : x * v * x⁻¹ = v)
    (flip : (x*y*x*y)*u*(x*y*x*y)⁻¹ = u⁻¹) :
    D.d u u⁻¹ ≤ 4 * D.d u v := by
  let w := x*u*x⁻¹
  have h1 : D.d v w = D.d u v := by
    have t := D.iso x v u
    rw [fixX, D.symm v u] at t
    exact t
  have h2 : D.d u w ≤ 2*D.d u v := by linarith [D.tri u v w]
  have hx : (x*y)*u*(x*y)⁻¹ = w := by
    rw [show (x*y)*u*(x*y)⁻¹ = x*(y*u*y⁻¹)*x⁻¹ by group]
    rw [fixY]
  have hu : (x*y)*w*(x*y)⁻¹ = u⁻¹ := by
    rw [← hx, ← flip]
    group
  have h3 := D.iso (x*y) u w
  rw [hx, hu] at h3
  linarith [D.tri u w u⁻¹]

theorem eighth (D : RankMetric G) (x y u v : G)
    (fixY : y * u * y⁻¹ = u) (fixX : x * v * x⁻¹ = v)
    (flip : (x*y*x*y)*u*(x*y*x*y)⁻¹ = u⁻¹)
    (motion : 1 / 2 ≤ D.d u u⁻¹) :
    1 / 8 ≤ D.d u v := by linarith [separation D x y u v fixY fixX flip]

end Separation
end Graviterra.Seven
#print axioms Graviterra.Seven.fixedD
#print axioms Graviterra.Seven.fixedG
#print axioms Graviterra.Seven.glue
#print axioms Graviterra.Seven.singleTest
#print axioms Graviterra.Seven.separation
#print axioms Graviterra.Seven.eighth

namespace Graviterra.Seven.Control

abbrev Triple := ℚ × ℚ × ℚ
def s (v : Triple) : Triple := (v.2.1,v.1,v.2.2)
def t (v : Triple) : Triple := (v.1,v.2.2,v.2.1)
def x (v : Triple) : Triple := (-v.1, v.2.1-v.1, v.2.2)
def a : Triple := (1,0,0)

theorem rationalSeed : Seed s t x a where
  s2 v := rfl
  t2 v := rfl
  x2 v := by simp [x]
  st v := rfl
  sx v := by
    simp only [s, x, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial⟩ <;> linarith
  fixedP := rfl
  fixedQ := by simp [x, s, a]
  fixedR := by simp [x, s, t, a]
  fixedF := by simp [x, s, t, a]

/-- The completed vector and its required image are independent even as rays. -/
theorem testFails (c d : ℚ) (h : c • label s t x a Point.g + d • t (label s t x a Point.g) = 0) :
    c = 0 ∧ d = 0 := by
  have h₁ := congrArg (fun v : Triple => v.1) h
  have h₂ := congrArg (fun v : Triple => v.2.1) h
  simp [label, x, a, t] at h₁ h₂
  constructor <;> linarith

end Graviterra.Seven.Control
#print axioms Graviterra.Seven.Control.rationalSeed
#print axioms Graviterra.Seven.Control.testFails

namespace Graviterra.Seven

/-- Rank arithmetic after the four-error incidence estimate in TAIL.md. -/
theorem tailCount (w b e l k : ℝ)
    (line : l ≤ 2*b + 3*e) (outside : k ≤ b + 3*e + l)
    (fan : (w-b)/3 - e ≤ 4*l + 3*k) : w ≤ 52*b + 93*e := by
  linarith

/-- Averaged separation and compression imply the circular prediction bound. -/
theorem circularLoss (spread loss movement gap : ℝ)
    (moves : spread/2 ≤ movement) (sep : movement ≤ 4*gap)
    (compress : gap ≤ 2*loss) : spread/16 ≤ loss := by
  linarith

/-- Reduction of the cosine test in FIBRES.md with frequency chosen at 3/7. -/
theorem atomPolynomial (a : ℝ) (lt : a < 1)
    (test : 2*(3*a^2*(1-a))*(1+3/7) ≤
      5*(3*a*(1-a)^2)*(1+(3/7)^2) + 9*(1-a)^3*(1+(3/7)^3)) :
    190*a^2 + 19*a - 111 ≤ 0 := by
  by_contra! pos
  have h := mul_pos (sub_pos.mpr lt) pos
  linarith only [h, test]

theorem atomCeiling (a : ℝ) (poly : 190*a^2 + 19*a - 111 ≤ 0) :
    a < 716/1000 := by
  by_contra! h
  linarith only [h, poly, sq_nonneg (a-716/1000)]

end Graviterra.Seven
#print axioms Graviterra.Seven.tailCount
#print axioms Graviterra.Seven.circularLoss
#print axioms Graviterra.Seven.atomPolynomial
#print axioms Graviterra.Seven.atomCeiling
