import TetraStereo.Combinatorics.UniversalOrbitChainMeasure

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! A signed square gate on the actual chain of trienes. The rows below
are rational combinations of the existing six-reading inverse. -/

abbrev Reading := Fin 6 → ℝ

def H (z : Reading) := (decode 0 0).atPoint z
def X (z : Reading) := (5/3 : ℝ) *
  (-(decode 0 1).atPoint z + (3/4 : ℝ) * (decode 0 2).atPoint z)
def S (z : Reading) := (decode 1 1).atPoint z -
  (3/2 : ℝ) * (decode 1 2).atPoint z + (9/16 : ℝ) * (decode 2 2).atPoint z

def a (p : V) := -p 1 + (3/4 : ℝ) * p 2
def b (p : V) := (3/4 : ℝ) * p 1 + p 2

@[simp] theorem H_measured (p : V) : H (measured p) = p 0 ^ 2 := by
  rw [H,decode_measured,pow_two]

@[simp] theorem X_measured (p : V) : X (measured p) = 5/3 * p 0 * a p := by
  simp only [X,decode_measured,a]
  ring

@[simp] theorem S_measured (p : V) : S (measured p) = a p ^ 2 := by
  simp only [S,decode_measured,a]
  ring

theorem square_identity {n : ℕ} (i : Fin n) (p : V) :
    H (Chain.observed i p) * S (Chain.observed i p) =
      (9/25 : ℝ) * X (Chain.observed i p) ^ 2 := by
  rw [Chain.observed_eq,H_measured,X_measured,S_measured]
  ring

def chart (t : ℝ) : V := WithLp.toLp 2
  ![3/5, (4/25 : ℝ) * (-4*t + 3*√(1-t^2)), (4/25 : ℝ) * (3*t + 4*√(1-t^2))]

@[simp] theorem chart_zero (t : ℝ) : chart t 0 = 3/5 := rfl

@[simp] theorem chart_a (t : ℝ) : a (chart t) = t := by
  norm_num [a,chart,Matrix.cons_val_two]
  ring

@[simp] theorem chart_b (t : ℝ) : b (chart t) = √(1-t^2) := by
  norm_num [b,chart,Matrix.cons_val_two]
  ring

@[simp] theorem chart_X (t : ℝ) : X (measured (chart t)) = t := by
  rw [X_measured,chart_zero,chart_a]
  ring

@[simp] theorem chart_H (t : ℝ) : H (measured (chart t)) = 9/25 := by
  rw [H_measured,chart_zero]
  norm_num

@[simp] theorem chart_S (t : ℝ) : S (measured (chart t)) = t ^ 2 := by
  rw [S_measured,chart_a]

theorem chart_continuous : Continuous chart := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_two] <;> fun_prop

theorem sq_coords (p : V) : ‖p‖^2 = p 0 ^2 + p 1 ^2 + p 2 ^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

theorem frame_norm (p : V) : ‖p‖^2 = p 0 ^2 + 16/25 * (a p ^2 + b p ^2) := by
  rw [sq_coords,a,b]
  ring

theorem frame_sub (p q : V) : ‖p-q‖^2 = (p 0 - q 0)^2 +
    16/25 * ((a p - a q)^2 + (b p - b q)^2) := by
  rw [frame_norm]
  simp only [a,b,PiLp.sub_apply]
  ring

theorem chart_radical {t : ℝ} (ht : |t| ≤ 1/8) :
    √(1-t^2)^2 = 1-t^2 ∧ 99/100 ≤ √(1-t^2) := by
  have hu := sq_le_sq.mpr (ht.trans (le_abs_self _))
  have hs := Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith)
  exact ⟨hs, by nlinarith [Real.sqrt_nonneg (1-t^2)]⟩

theorem chart_unit {t : ℝ} (ht : |t| ≤ 1/8) : ‖chart t‖ = 1 := by
  have h := frame_norm (chart t)
  rw [chart_zero,chart_a,chart_b,(chart_radical ht).1] at h
  nlinarith [norm_nonneg (chart t)]

theorem chart_close {t : ℝ} (ht : |t| ≤ 1/8) : ‖chart t - chart 0‖ ≤ 101/1000 := by
  have h := frame_sub (chart t) (chart 0)
  rw [chart_zero,chart_zero,chart_a,chart_a,chart_b,chart_b] at h
  norm_num at h
  have hu := sq_le_sq.mpr (ht.trans (le_abs_self _))
  have hl := (chart_radical ht).2
  have hh : √(1-t^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
  have hw : (√(1-t^2)-1)^2 ≤ (1/100 : ℝ)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (show (0:ℝ)<1/100 by norm_num), abs_le]
    constructor <;> linarith
  nlinarith

theorem carrier_ref (i : Fin 3) : 524/25 ≤ ⟪chart 0,lift (carrier i)⟫_ℝ := by
  fin_cases i <;> norm_num [chart,carrier,lift,PiLp.inner_apply,Fin.sum_univ_succ,
    Matrix.cons_val_two]

theorem chart_margin {t : ℝ} (ht : |t| ≤ 1/8) (i : Fin 3) :
    (63/100 : ℝ) < ⟪chart t,lift (carrier i)⟫_ℝ / ‖lift (carrier i)‖ := by
  have h := abs_le.mp (abs_real_inner_le_norm (chart t - chart 0) (lift (carrier i)))
  rw [inner_sub_left] at h
  have e := carrier_sq i
  have z : 0 < ‖lift (carrier i)‖ := by nlinarith [norm_nonneg (lift (carrier i))]
  have u : ‖lift (carrier i)‖ ≤ 2831/100 := by nlinarith
  rw [lt_div_iff₀ z]
  nlinarith [carrier_ref i,mul_le_mul_of_nonneg_right (chart_close ht) z.le]

def Signed (p : V) : Prop := ‖p‖ = 1 ∧ ∀ i, 0 < ⟪p,lift (carrier i)⟫_ℝ

theorem chart_signed {t : ℝ} (ht : |t| ≤ 1/8) : Signed (chart t) := by
  refine ⟨chart_unit ht,fun i => ?_⟩
  have z : 0 < ‖lift (carrier i)‖ := by nlinarith [carrier_sq i,norm_nonneg (lift (carrier i))]
  exact (div_pos_iff_of_pos_right z).mp (lt_trans (by norm_num) (chart_margin ht i))

theorem actual_margin {n : ℕ} (k : Fin n) {t : ℝ} (ht : |t| ≤ 1/8)
    (i : Fin 3) (j : Fin 4) :
    (63/100 : ℝ) < ⟪chart t,(Chain.probe k i).normals .E Chain.point j⟫_ℝ /
      ‖(Chain.probe k i).normals .E Chain.point j‖ := by
  rw [Chain.ray_normalized]
  exact chart_margin ht i

assert_kernel_only square_identity
assert_kernel_only chart_continuous
assert_kernel_only chart_signed
assert_kernel_only actual_margin

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
