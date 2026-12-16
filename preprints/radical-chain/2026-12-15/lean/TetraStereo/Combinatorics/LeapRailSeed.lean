import TetraStereo.KernelOnly
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation

/-! # The fixed rational seed and its unreduced integer recurrence -/
namespace TetraStereo.Combinatorics.Universal.Rail
noncomputable section

def c : Fin 3 → ℤ := ![4,5,-9]

def seed : ℕ → ℕ × ℕ
  | 0 => (78,2^18)
  | i+1 =>
    let (a,b) := seed i
    (3*a*(b+4*a)*(b+5*a)*(b-9*a),4096*b^4)

def N (i : ℕ) := (seed i).1
def D (i : ℕ) := (seed i).2
def R (i : ℕ) : Fin 3 → ℕ := ![D i+4*N i,D i+5*N i,D i-9*N i]
def x (i : ℕ) : ℝ := (N i : ℝ)/D i
def A (i : ℕ) (j : Fin 3) : ℝ := (1+c j*x i)/3
def point (i : ℕ) (j : Fin 3) : ℝ := Real.sqrt (A i j)

theorem N_zero : N 0 = 78 := rfl
theorem D_zero : D 0 = 2^18 := rfl
theorem N_succ (i : ℕ) : N (i+1) = 3*N i*R i 0*R i 1*R i 2 := rfl
theorem D_succ (i : ℕ) : D (i+1) = 4096*D i^4 := rfl

theorem D_pos (i : ℕ) : 0 < D i := by
  induction i with
  | zero => rw [D_zero]; decide
  | succ i ih => rw [D_succ]; positivity

theorem seed_bound (i : ℕ) : 3000 * N i < D i := by
  induction i with
  | zero => rw [D_zero,N_zero]; decide
  | succ i ih =>
    have a : R i 0 ≤ 2 * D i := by change D i + 4*N i ≤ _; omega
    have b : R i 1 ≤ 2 * D i := by change D i + 5*N i ≤ _; omega
    have d : R i 2 ≤ D i := Nat.sub_le _ _
    rw [N_succ,D_succ]
    calc
      _ = (3000*N i)*3*R i 0*R i 1*R i 2 := by ring
      _ ≤ D i*3*(2*D i)*(2*D i)*D i :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 3 ih.le) a) b) d
      _ = 12 * D i ^ 4 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (D_pos i) _)

theorem R_pos (i : ℕ) (j : Fin 3) : 0 < R i j := by
  have h := seed_bound i
  fin_cases j
  · change 0 < D i + 4*N i; omega
  · change 0 < D i + 5*N i; omega
  · change 0 < D i - 9*N i; omega

theorem R_eq (i : ℕ) (j : Fin 3) : (R i j:ℝ) = D i + c j*(N i:ℝ) := by
  have h := seed_bound i
  fin_cases j
  · change ((D i + 4*N i : ℕ) : ℝ) = D i + ((4 : ℤ) : ℝ)*N i
    push_cast; rfl
  · change ((D i + 5*N i : ℕ) : ℝ) = D i + ((5 : ℤ) : ℝ)*N i
    push_cast; rfl
  · change ((D i - 9*N i : ℕ) : ℝ) = D i + ((-9 : ℤ) : ℝ)*N i
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

assert_kernel_only seed_bound
assert_kernel_only R_eq
end
end TetraStereo.Combinatorics.Universal.Rail
