import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStiffness

/-!
# The sole redundant parameter is a smoothing scale on a purely quadratic edge
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

namespace Stretch
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {p q : Stretch}


variable [Nontrivial Y]

theorem rest_eq (h : (p.pull : Y → Y) = q.pull) : p.rest = q.rest := by
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  have he (x : Y) (hx : x ≠ 0) :
      p.rest^2 * (‖x‖^2+q.a^2) = q.rest^2 * (‖x‖^2+p.a^2) := by
    have ev : (p.rest*q.radius x)^2 = (q.rest*p.radius x)^2 :=
      congrArg (fun r : ℝ => r^2) (ratios h hx)
    rwa [mul_pow,mul_pow,radius_sq,radius_sq] at ev
  have he' := he ((2:ℝ) • y) (smul_ne_zero (by norm_num) hy)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he'
  have e : (p.rest^2 - q.rest^2) * (3*‖y‖^2) = 0 := by
    linear_combination he' - he y hy
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))))
  exact (sq_eq_sq₀ p.hr q.hr).mp heq

theorem softening_eq (h : (p.pull : Y → Y) = q.pull) (hp : 0 < p.rest) : p.a = q.a := by
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  have e := ratios h hy
  rw [← rest_eq h] at e
  have hs := congrArg (fun r : ℝ => r^2) (mul_left_cancel₀ hp.ne' e)
  simp only [radius_sq,add_right_inj] at hs
  exact (sq_eq_sq₀ p.ha.le q.ha.le).mp hs.symm

def Same (p q : Stretch) : Prop :=
  p.k = q.k ∧ p.rest = q.rest ∧ (0 < p.rest → p.a = q.a)

theorem same_iff : (p.pull : Y → Y) = q.pull ↔ Same p q := by
  refine ⟨fun h => ⟨stiffness_eq h,rest_eq h,softening_eq h⟩,?_⟩
  rintro ⟨hk,hr,ha⟩
  funext y
  rcases p.hr.eq_or_lt with h|h
  · simp [pull,hk,← hr,← h]
  · simp [pull,radius,hk,hr,ha h]
end Stretch

assert_kernel_only Stretch.rest_eq
assert_kernel_only Stretch.softening_eq
assert_kernel_only Stretch.same_iff

end TetraStereo.Engine.RingSaddle.Passage
end
