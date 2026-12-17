import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fibre statements for Gaussian flags. The probability law and arithmetic
comparison are separate arguments. -/
noncomputable section
namespace Graviterra.Flag

inductive Axis where
  | first
  | second
  | parity
  deriving DecidableEq

variable (K : Type*) [Field K]

def vector : Axis → K × K
  | .first => (1, 0)
  | .second => (0, 1)
  | .parity => (1, 1)

def line (i : Axis) := Submodule.span K ({vector K i} : Set (K × K))

theorem line_rank (i : Axis) : Module.finrank K (line K i) = 1 := by
  apply finrank_span_singleton
  cases i <;> simp [vector, Prod.ext_iff]

theorem distinct_lines {i j : Axis} (h : i ≠ j) : line K i ⊓ line K j = ⊥ := by
  apply bot_unique
  intro z hz
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hz).1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hz).2
  rw [Submodule.mem_bot, ← ha]
  rw [← ha] at hb
  cases i <;> cases j <;> first | contradiction | simp [vector, Prod.ext_iff] at hb ⊢; grind

def step (i : Axis) (u v t : ℝ) : Submodule K (K × K) :=
  if t ≤ v then ⊤ else if t ≤ u then line K i else ⊥

theorem decreasing (i : Axis) (u v : ℝ) : Antitone (step K i u v) := by
  intro a b hab
  unfold step
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | linarith

def hit (a u : ℝ) : ℕ := if a ≤ u then 1 else 0

def rk (U : Submodule K (K × K)) : ℕ := Module.finrank K U

@[simp] theorem rk_bot : rk K ⊥ = 0 := by simp [rk]
@[simp] theorem rk_top : rk K ⊤ = 2 := by simp [rk, Module.finrank_prod]
@[simp] theorem rk_line (i : Axis) : rk K (line K i) = 1 := line_rank K i

theorem two_flags (i j : Axis) (u v r s a b : ℝ) (h : v ≤ u) (k : s ≤ r) :
    rk K (step K i u v a ⊓ step K j r s b : Submodule K (K × K)) =
    if i = j then hit a u * hit b r + hit a v * hit b s
    else hit a u * hit b s + hit a v * hit b r := by
  by_cases ij : i = j
  · subst j
    unfold step hit
    by_cases ha : a ≤ v <;> by_cases ha' : a ≤ u <;> by_cases hb : b ≤ s <;> by_cases hb' : b ≤ r <;>
      first | linarith | simp [ha, ha', hb, hb']
  · have hL := distinct_lines K ij
    rw [if_neg ij]
    unfold step hit
    by_cases ha : a ≤ v <;> by_cases ha' : a ≤ u <;> by_cases hb : b ≤ s <;> by_cases hb' : b ≤ r <;>
      first | linarith | simp [ha, ha', hb, hb', hL]

def score (a b u v : ℝ) := a * u + b * v

theorem ordered {a b u v : ℝ} (hab : b ≤ a) (huv : v ≤ u) :
    score a b v u ≤ score a b u v := by
  unfold score
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huv)]

theorem lift (a b u v t : ℝ) :
    score (a + t) (b + t) u v = score a b u v + t * (u + v) := by
  unfold score
  ring

theorem centered_pair (a b c d u v : ℝ) :
    score a b u v * score c d u v + score a b v u * score c d v u =
    (a*c + b*d)*(u^2 + v^2) + 2*(a*d + b*c)*u*v := by
  unfold score
  ring

theorem no_shared_coordinates {E : Type*} [AddCommGroup E] (x y z w : E)
    (h1 : x+y = w) (h2 : x+z = w) (h3 : y+z = w) : x = y ∧ y = z := by
  exact ⟨add_right_cancel (h2.trans h3.symm), add_left_cancel (h1.trans h2.symm)⟩

end Graviterra.Flag

namespace Graviterra.Flag

/-- Covariance in units of log 2. The final entry is the signed line coordinate. -/
def gram (u a b c d x y z w : ℝ) :=
  a*x/2 + b*y/4 + (u-3*u^2/4)*c*z + d*w/2

theorem positive_variance {u : ℝ} (h : 0 < u) (k : u ≤ 1) : 0 < u-3*u^2/4 := by
  nlinarith [mul_nonneg h.le (sub_nonneg.mpr k)]

/-- Four nonzero shapes T, B, P and U. The last entry pairs different B lines. -/
theorem entropy_table (u : ℝ) :
    gram u 2 0 0 0 2 0 0 0 = 2 ∧
    gram u 1 0 0 1 1 0 0 1 = 1 ∧
    gram u (3/2) 1 0 (1/2) (3/2) 1 0 (1/2) = 3/2 ∧
    gram u u u 1 0 u u 1 0 = u ∧
    gram u 2 0 0 0 1 0 0 1 = 1 ∧
    gram u 2 0 0 0 (3/2) 1 0 (1/2) = 3/2 ∧
    gram u 2 0 0 0 u u 1 0 = u ∧
    gram u (3/2) 1 0 (1/2) 1 0 0 1 = 1 ∧
    gram u (3/2) 1 0 (1/2) u u 1 0 = u ∧
    gram u 1 0 0 1 1 0 0 (-1) = 0 := by
  unfold gram
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem third_ray (t r s : ℝ) :
    (t+r)^2/2 + (t+s)^2/2 - (r+s)^2/4 - (t+(r-s)/2)^2 = 2*t*s := by
  ring

end Graviterra.Flag

#print axioms Graviterra.Flag.two_flags
#print axioms Graviterra.Flag.entropy_table
#print axioms Graviterra.Flag.third_ray
