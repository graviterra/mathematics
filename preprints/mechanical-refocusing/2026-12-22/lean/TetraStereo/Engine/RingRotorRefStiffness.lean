import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStretch

/-!
# The force law determines stiffness, including on zero-rest edges
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

namespace Stretch
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {p q : Stretch}


theorem coefficients (h : (p.pull : Y → Y) = q.pull) {y : Y} (hy : y ≠ 0) :
    -p.k + p.k*p.rest/p.radius y = -q.k + q.k*q.rest/q.radius y := by
  have he := congrFun h y
  simp only [pull,← add_smul] at he
  exact (smul_left_injective ℝ hy) he

omit [InnerProductSpace ℝ Y] in
theorem radius_ge (p : Stretch) (y : Y) : ‖y‖ ≤ p.radius y := by
  rw [radius]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

variable [Nontrivial Y]

theorem stiffness_le (h : (p.pull : Y → Y) = q.pull) : p.k ≤ q.k := by
  by_contra! hn
  have hp := sub_pos.mpr hn
  have hr := mul_nonneg p.hk.le p.hr
  obtain ⟨y,hy⟩ := NormedSpace.exists_lt_norm ℝ Y (p.k*p.rest/(p.k-q.k))
  have hn' : y ≠ 0 := norm_pos_iff.mp ((div_nonneg hr hp.le).trans_lt hy)
  have he := coefficients h hn'
  have hlt := (div_lt_iff₀ hp).mp (hy.trans_le (p.radius_ge y))
  have ha := (div_lt_iff₀ (p.radius_positive y)).mpr (show p.k*p.rest < (p.k-q.k)*p.radius y
    by rwa [mul_comm (p.k-q.k)])
  have hb := div_nonneg (mul_nonneg q.hk.le q.hr) (q.radius_positive y).le
  linarith

theorem stiffness_eq (h : (p.pull : Y → Y) = q.pull) : p.k = q.k :=
  le_antisymm (stiffness_le h) (stiffness_le h.symm)

theorem ratios (h : (p.pull : Y → Y) = q.pull) {y : Y} (hy : y ≠ 0) :
    p.rest*q.radius y = q.rest*p.radius y := by
  have he := coefficients h hy
  rw [stiffness_eq h,add_right_inj,mul_div_assoc,mul_div_assoc] at he
  have he' := mul_left_cancel₀ q.hk.ne' he
  exact (div_eq_div_iff (p.radius_positive y).ne' (q.radius_positive y).ne').mp he'

end Stretch

assert_kernel_only Stretch.coefficients
assert_kernel_only Stretch.radius_ge
assert_kernel_only Stretch.stiffness_le
assert_kernel_only Stretch.stiffness_eq
assert_kernel_only Stretch.ratios

end TetraStereo.Engine.RingSaddle.Passage
end
