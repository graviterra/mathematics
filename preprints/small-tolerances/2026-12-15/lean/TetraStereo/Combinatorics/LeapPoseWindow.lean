import TetraStereo.KernelOnly
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Option

/-! # Room for a rational approximation of the small-tolerance grid

The probe radius squared is S M. The scaled sphere has radius squared R + 1.
The surplus R - S M can be absorbed by the x coordinate of a witness.
-/
namespace TetraStereo.Combinatorics.Universal.LeapPose
noncomputable section

def S {K : Type} [Field K] (M : K) := M^2 + 1
def D {K : Type} [Field K] (n : ℕ) (M : K) := 1/(M*((n:K)-1))
def w {K : Type} [Field K] (n : ℕ) (M : K) := 1-D n M^2
def v {K : Type} [Field K] (n : ℕ) (M : K) := (S M * w n M^2 - 1)/(2*w n M)
def T (M : ℝ) := (S M-2)^2/((S M+1)*(S M+16))

structure Good (n : ℕ) (M R t : ℝ) : Prop where
  count : 3 ≤ n
  size : 4 ≤ M
  low : S M ≤ R
  high : R ≤ S M + D n M^2/16
  pos : 0 < t
  bound : t*(R+1)*(S M+16) ≤ (S M-2)^2

variable {n : ℕ} {M R t : ℝ}

theorem sizeS (h : 4 ≤ M) : 17 ≤ S M := by unfold S; nlinarith

theorem spacing (hn : 3 ≤ n) (h : 4 ≤ M) :
    0 < D n M ∧ D n M ≤ 1/8 ∧ 2*M*D n M ≤ 1 ∧
    ((n:ℝ)-1)*D n M = 1/M := by
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  have b : 0 < (n:ℝ)-1 := by linarith
  have c : 0 < M := by linarith
  have d : 0 < M*((n:ℝ)-1) := by positivity
  unfold D
  refine ⟨by positivity,(div_le_iff₀ d).mpr (by nlinarith),?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ d]
    nlinarith
  field_simp

theorem exact_window (hn : 3 ≤ n) (h : 4 ≤ M) : Good n M (S M) (T M) := by
  have := sizeS h
  have a : 0 < S M-2 := by linarith
  have b : 0 < (S M+1)*(S M+16) := by positivity
  refine ⟨hn,h,le_rfl,by nlinarith [sq_nonneg (D n M)],?_,?_⟩
  · unfold T; positivity
  rw [T,mul_assoc,div_mul_cancel₀ _ b.ne']

theorem tilt (hn : 3 ≤ n) (h : 4 ≤ M) :
    S M / 3 < v n M ∧ v n M < S M / 2 ∧
    (S M*w n M - v n M)^2 = S M + v n M^2 ∧ 3 < S M*w n M - v n M := by
  have s := sizeS h
  obtain ⟨a,b,_⟩ := spacing hn h
  have lo : 63/64 ≤ w n M := by unfold w; nlinarith
  have hi : w n M < 1 := by unfold w; nlinarith
  have wp : 0 < 2*w n M := by linarith
  have x : S M/3 < v n M := by
    rw [v,lt_div_iff₀ wp]
    have r : 1/4 ≤ (w n M)^2-2/3*w n M := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ S M),s]
  have y : v n M < S M/2 := by
    rw [v,div_lt_iff₀ wp]
    have r : w n M^2 ≤ w n M := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left r (by linarith : 0 ≤ S M)]
  have e : v n M * (2*w n M) = S M*w n M^2-1 := div_mul_cancel₀ _ wp.ne'
  refine ⟨x,y,?_,?_⟩
  · linear_combination -S M * e
  linarith only [s,y,mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ S M)]

theorem cap (h : Good n M R t) :
    t*(R+1) < S M-4 ∧
    t*(R+1)*(S M*(v n M^2+S M)) < ((S M-3)*v n M)^2 := by
  have s := sizeS h.size
  have r : 0 < R+1 := by linarith [h.low]
  have p : 0 < S M + 16 := by linarith
  have b := h.bound
  have z := (tilt h.count h.size).1
  have vp : 0 < v n M := by linarith
  constructor
  · apply (mul_lt_mul_iff_left₀ p).mp
    exact b.trans_lt (by nlinarith)
  have c : S M * (v n M ^ 2 + S M) ≤ (S M + 9)*v n M^2 := by nlinarith
  have a : (S M - 2)^2 * (S M + 9) < (S M - 3)^2 * (S M + 16) := by nlinarith
  have q := mul_le_mul_of_nonneg_right b (show 0 ≤ S M+9 by linarith)
  have l : t*(R+1)*(S M+9) < (S M-3)^2 :=
    (mul_lt_mul_iff_left₀ p).mp (by linarith only [q,a])
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left c (mul_pos h.pos r).le).trans_lt
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right l (sq_pos_of_pos vp))

assert_kernel_only exact_window
assert_kernel_only tilt
assert_kernel_only cap
end
end TetraStereo.Combinatorics.Universal.LeapPose
